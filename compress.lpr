program compress;

//Free Pascal port of (N)compress – LZW file compression
//Version 1.0 – 20-04-2026
//License : MIT
//Author  : www.xelitan.com
//
//Based on compress.c by Spencer W. Thomas et al., modernised by Mike Frysinger.

//Usage:
//   compress -c <input_file> <output_file>   LZW compress
//   compress -d <input_file> <output_file>   LZW decompress

// File format: classic Unix .Z compress format
//    Byte 0 : 0x1F  (magic 1)
//    Byte 1 : 0x9D  (magic 2)
//    Byte 2 : maxbits | BLOCK_MODE  (compression parameters)
//    Then   : variable-width LZW codes, LSB-first bit packing


{$mode objfpc}{$H+}
{$RANGECHECKS OFF}
{$OVERFLOWCHECKS OFF}

uses
  Classes, SysUtils;

{ ── Constants ───────────────────────────────────────────────── }
const
  MAGIC_1    = Byte($1F);
  MAGIC_2    = Byte($9D);
  BIT_MASK   = $1F;
  BLOCK_MODE = $80;

  BITS       = 16;        { maximum bits per code }
  HSIZE      = 69001;     { hash-table size for BITS=16, ~95% occupancy }
  INIT_BITS  = 9;         { starting bits per code }
  FIRST      = 257;       { first free code }
  CLEAR_CODE = 256;       { table-clear code }
  CHECK_GAP  = 10000;     { bytes between ratio checks }

  IBUFSIZ    = 8192;
  OBUFSIZ    = 8192;

{ ── Types ───────────────────────────────────────────────────── }
type
  CodeInt  = LongInt;
  CountInt = LongInt;

{ ── Globals ─────────────────────────────────────────────────── }
var
  { tab_prefixof(i) = codetab[i]
    tab_suffixof(i) = byte i of the htab byte-array (reuse as suffix store) }
  htab    : array[0..HSIZE-1] of CountInt;
  codetab : array[0..HSIZE-1] of Word;

  bytes_in  : LongInt;
  bytes_out : LongInt;

  { Large buffers – declared globally to keep them off the stack }
  comp_inbuf   : array[0..IBUFSIZ+63]       of Byte;
  comp_outbuf  : array[0..OBUFSIZ+2048-1]   of Byte;
  decomp_inbuf : array[0..IBUFSIZ+63]       of Byte;
  decomp_outbuf: array[0..OBUFSIZ-1]        of Byte;
  de_stack     : array[0..HSIZE]            of Byte;

{ ── suffix-table access (mirrors C macro tab_suffixof) ──────── }
function SuffixOf(i: CodeInt): Byte; inline;
begin
  Result := PByte(@htab[0])[i];
end;

procedure SetSuffix(i: CodeInt; v: Byte); inline;
begin
  PByte(@htab[0])[i] := v;
end;

{ ── prefix-table access ─────────────────────────────────────── }
function PrefixOf(i: CodeInt): Word; inline;
begin
  Result := codetab[i];
end;

procedure SetPrefix(i: CodeInt; v: Word); inline;
begin
  codetab[i] := v;
end;

{ ═══════════════════════════════════════════════════════════════
  LZW COMPRESS
  ═══════════════════════════════════════════════════════════════ }
procedure DoCompress(fdin, fdout: TStream);
label
  hfound_label, next_label, next2_label, endlop_label;
var
  outbits    : Integer;
  boff       : Integer;
  n_bits     : Integer;
  stcode     : Integer;
  free_ent   : CodeInt;
  extcode    : CodeInt;
  mxbits     : Integer;

  ratio      : Integer;
  checkpoint : LongInt;
  rsize      : Integer;
  rpos       : Integer;
  rlop       : Integer;

  fcode_code : LongInt;
  fcode_ent  : Word;
  fcode_c    : Byte;

  hp         : LongInt;
  fc         : LongInt;
  chunk_i    : LongInt;
  disp       : LongInt;
  rat        : LongInt;
  tail_bytes : LongInt;

  { ── Emit n-bit code c into outbuf at bit position outbits ── }
  procedure OutputCode(c: CodeInt; n: Integer);
  var
    p  : Integer;
    iv : Int64;
  begin
    p  := outbits shr 3;
    iv := Int64(c) shl (outbits and 7);
    comp_outbuf[p]   := comp_outbuf[p]   or Byte(iv          and $FF);
    comp_outbuf[p+1] := comp_outbuf[p+1] or Byte((iv shr  8) and $FF);
    comp_outbuf[p+2] := comp_outbuf[p+2] or Byte((iv shr 16) and $FF);
    Inc(outbits, n);
  end;

  { ── Flush OBUFSIZ bytes, preserve overflow ── }
  procedure FlushOutput;
  var
    nb : Integer;
  begin
    fdout.WriteBuffer(comp_outbuf[0], OBUFSIZ);
    Inc(bytes_out, OBUFSIZ);
    outbits := outbits - (OBUFSIZ shl 3);
    boff    := -(((OBUFSIZ shl 3) - boff) mod (n_bits shl 3));
    nb      := (outbits shr 3) + 1;
    Move(comp_outbuf[OBUFSIZ], comp_outbuf[0], nb);
    FillChar(comp_outbuf[nb], OBUFSIZ, 0);
  end;

  { ── Reset for new block (after CLEAR code) ── }
  procedure ResetComp;
  begin
    n_bits   := INIT_BITS;
    stcode   := 1;
    free_ent := FIRST;
    extcode  := CodeInt(1) shl n_bits;
    if n_bits < mxbits then Inc(extcode);
  end;

begin
  mxbits := BITS;

  FillChar(comp_outbuf, SizeOf(comp_outbuf), 0);
  bytes_in  := 0;
  bytes_out := 0;

  { 3-byte header }
  comp_outbuf[0] := MAGIC_1;
  comp_outbuf[1] := MAGIC_2;
  comp_outbuf[2] := Byte(mxbits or BLOCK_MODE);
  boff      := 3 shl 3;
  outbits   := 3 shl 3;

  { Clear hash table (-1 = empty) }
  FillChar(htab, SizeOf(htab), $FF);

  ratio      := 0;
  checkpoint := CHECK_GAP;
  ResetComp;
  fcode_code := 0;
  fcode_ent  := 0;
  fcode_c    := 0;
  hp         := 0;
  fc         := 0;

  rsize := fdin.Read(comp_inbuf[0], IBUFSIZ);
  while rsize > 0 do begin

    if bytes_in = 0 then begin
      fcode_ent := comp_inbuf[0];
      rpos      := 1;
    end else
      rpos := 0;
    rlop := 0;

    repeat
      { ── Widen code if table nearly full ── }
      if (free_ent >= extcode) and (fcode_ent < FIRST) then begin
        if n_bits < mxbits then begin
          boff    := outbits - 1 +
                     ((n_bits shl 3) -
                      ((outbits - boff - 1 + (n_bits shl 3)) mod (n_bits shl 3)));
          outbits := boff;
          Inc(n_bits);
          if n_bits < mxbits then
            extcode := (CodeInt(1) shl n_bits) + 1
          else
            extcode :=  CodeInt(1) shl n_bits;
        end else begin
          extcode := (CodeInt(1) shl 16) + OBUFSIZ;
          stcode  := 0;
        end;
      end;

      { ── Adaptive reset if compression ratio falls ── }
      if (stcode = 0) and (bytes_in >= checkpoint) and (fcode_ent < FIRST) then begin
        checkpoint := bytes_in + CHECK_GAP;
        if bytes_in > LongInt($007FFFFF) then begin
          rat := (bytes_out + (outbits shr 3)) shr 8;
          if rat = 0 then rat := LongInt($7FFFFFFF)
          else            rat := bytes_in div rat;
        end else
          rat := (bytes_in shl 8) div (bytes_out + (outbits shr 3));

        if rat >= ratio then
          ratio := Integer(rat)
        else begin
          ratio := 0;
          FillChar(htab, SizeOf(htab), $FF);
          OutputCode(CLEAR_CODE, n_bits);
          boff    := outbits - 1 +
                     ((n_bits shl 3) -
                      ((outbits - boff - 1 + (n_bits shl 3)) mod (n_bits shl 3)));
          outbits := boff;
          ResetComp;
        end;
      end;

      { ── Flush if output buffer full ── }
      if outbits >= (OBUFSIZ shl 3) then
        FlushOutput;

      { ── How many chars can we process in this pass? ── }
      chunk_i := rsize - rlop;
      if CodeInt(chunk_i) > extcode - free_ent then
        chunk_i := extcode - free_ent;
      if chunk_i > ((SizeOf(comp_outbuf) - 32) * 8 - outbits) div n_bits then
        chunk_i := ((SizeOf(comp_outbuf) - 32) * 8 - outbits) div n_bits;
      if (stcode = 0) and (chunk_i > checkpoint - bytes_in) then
        chunk_i := checkpoint - bytes_in;
      Inc(rlop,     Integer(chunk_i));
      Inc(bytes_in, Integer(chunk_i));

      { ── Inner LZW encoding loop (with gotos matching original) ── }
      goto next_label;

hfound_label:
      fcode_ent := codetab[hp];

next_label:
      if rpos >= rlop then goto endlop_label;

next2_label:
      fcode_c    := comp_inbuf[rpos];
      Inc(rpos);
      fcode_code := (LongInt(fcode_c) shl 16) or LongInt(fcode_ent);
      fc         := fcode_code;
      hp         := (LongInt(fcode_c) shl (BITS - 8)) xor LongInt(fcode_ent);

      if htab[hp] = fc then goto hfound_label;

      if htab[hp] <> -1 then begin
        disp := (HSIZE - hp) - 1;
        repeat
          hp := hp - disp;
          if hp < 0 then Inc(hp, HSIZE);
          if htab[hp] = fc then goto hfound_label;
        until htab[hp] = -1;
      end;

      { Miss: output current code, start new string }
      OutputCode(CodeInt(fcode_ent), n_bits);
      fc        := fcode_code;
      fcode_ent := fcode_c;
      if stcode <> 0 then begin
        codetab[hp] := Word(free_ent);
        Inc(free_ent);
        htab[hp] := fc;
      end;
      goto next_label;

endlop_label:
      if (fcode_ent >= FIRST) and (rpos < rsize) then goto next2_label;

      if rpos > rlop then begin
        Inc(bytes_in, rpos - rlop);
        rlop := rpos;
      end;
    until rlop >= rsize;

    rsize := fdin.Read(comp_inbuf[0], IBUFSIZ);
  end;

  { Output the last pending code }
  if bytes_in > 0 then
    OutputCode(CodeInt(fcode_ent), n_bits);

  { Flush remaining partial buffer }
  tail_bytes := (outbits + 7) shr 3;
  fdout.WriteBuffer(comp_outbuf[0], tail_bytes);
  Inc(bytes_out, tail_bytes);
end;

{ ═══════════════════════════════════════════════════════════════
  LZW DECOMPRESS
  ═══════════════════════════════════════════════════════════════ }
procedure DoDecompress(fdin, fdout: TStream);
label
  resetbuf_label;
var
  stackp     : Integer;
  code       : CodeInt;
  finchar    : Integer;
  oldcode    : CodeInt;
  incode     : CodeInt;
  inbits     : Integer;
  posbits    : Integer;
  outpos     : Integer;
  insize     : Integer;
  bitmask    : Integer;
  free_ent   : CodeInt;
  maxcode    : CodeInt;
  maxmaxcode : CodeInt;
  n_bits     : Integer;
  rsize      : Integer;
  blkMode    : Integer;   { non-zero if block-mode (BLOCK_MODE flag set in header) }
  mxbits     : Integer;
  ci         : Integer;
  buf_o      : Integer;
  buf_e      : Integer;
  buf_ii     : Integer;
  slen       : Integer;
  chunk      : Integer;

  { ── Read next n_bits-wide code from decomp_inbuf ── }
  procedure InputCode;
  var p: Integer;
  begin
    p    := posbits shr 3;
    code := ( ( LongInt(decomp_inbuf[p])
              or (LongInt(decomp_inbuf[p+1]) shl 8)
              or (LongInt(decomp_inbuf[p+2]) shl 16) )
            shr (posbits and 7) ) and bitmask;
    Inc(posbits, n_bits);
  end;

begin
  bytes_in  := 0;
  bytes_out := 0;
  insize    := 0;
  rsize     := 0;

  { Read header (need at least 3 bytes) }
  while (insize < 3) do begin
    rsize := fdin.Read(decomp_inbuf[insize], IBUFSIZ);
    if rsize <= 0 then Break;
    Inc(insize, rsize);
  end;

  if (insize < 3) or (decomp_inbuf[0] <> MAGIC_1) or (decomp_inbuf[1] <> MAGIC_2) then
    raise Exception.Create('Not in compressed format');

  mxbits  := decomp_inbuf[2] and BIT_MASK;
  blkMode := Integer(decomp_inbuf[2]) and Integer(BLOCK_MODE);

  if mxbits > BITS then
    raise Exception.CreateFmt(
      'Compressed with %d bits, can only handle %d bits', [mxbits, BITS]);

  maxmaxcode := CodeInt(1) shl mxbits;
  bytes_in   := insize;

  n_bits  := INIT_BITS;
  bitmask := (1 shl n_bits) - 1;
  if n_bits = mxbits then maxcode := maxmaxcode
  else                     maxcode := (CodeInt(1) shl n_bits) - 1;

  oldcode := -1;
  finchar := 0;
  outpos  := 0;
  posbits := 3 shl 3;   { skip 3-byte header }

  if blkMode <> 0 then free_ent := FIRST
  else                  free_ent := 256;

  { Initialise decode table: first 256 suffixes are themselves }
  FillChar(codetab[0], 256 * SizeOf(Word), 0);
  for ci := 255 downto 0 do
    SetSuffix(ci, Byte(ci));

  repeat
resetbuf_label:
    buf_o := posbits shr 3;
    if buf_o <= insize then buf_e := insize - buf_o else buf_e := 0;
    for buf_ii := 0 to buf_e - 1 do
      decomp_inbuf[buf_ii] := decomp_inbuf[buf_ii + buf_o];
    insize  := buf_e;
    posbits := 0;

    if insize < SizeOf(decomp_inbuf) - IBUFSIZ then begin
      rsize := fdin.Read(decomp_inbuf[insize], IBUFSIZ);
      if rsize < 0 then raise Exception.Create('Read error during decompress');
      Inc(insize, rsize);
    end;

    if rsize > 0 then
      inbits := ((insize - insize mod n_bits) shl 3)
    else
      inbits := (insize shl 3) - (n_bits - 1);

    while inbits > posbits do begin
      { Widen code width when table is full }
      if free_ent > maxcode then begin
        posbits := (posbits - 1) +
                   ((n_bits shl 3) -
                    ((posbits - 1 + (n_bits shl 3)) mod (n_bits shl 3)));
        Inc(n_bits);
        if n_bits = mxbits then maxcode := maxmaxcode
        else                     maxcode := (CodeInt(1) shl n_bits) - 1;
        bitmask := (1 shl n_bits) - 1;
        goto resetbuf_label;
      end;

      InputCode;

      if oldcode = -1 then begin
        { First code: must be a literal }
        if code >= 256 then
          raise Exception.Create('Corrupt input: first code >= 256');
        finchar        := Integer(code);
        oldcode        := code;
        decomp_outbuf[outpos] := Byte(finchar);
        Inc(outpos);
      end else if (code = CLEAR_CODE) and (blkMode <> 0) then begin
        { Table reset }
        FillChar(codetab[0], 256 * SizeOf(Word), 0);
        free_ent := FIRST - 1;
        posbits  := (posbits - 1) +
                    ((n_bits shl 3) -
                     ((posbits - 1 + (n_bits shl 3)) mod (n_bits shl 3)));
        n_bits  := INIT_BITS;
        bitmask := (1 shl n_bits) - 1;
        if n_bits = mxbits then maxcode := maxmaxcode
        else                     maxcode := (CodeInt(1) shl n_bits) - 1;
        goto resetbuf_label;
      end else begin
        incode  := code;
        stackp  := HSIZE;

        { KwKwK: code equals the next free entry }
        if code >= free_ent then begin
          if code > free_ent then
            raise Exception.Create('Corrupt input: code > free_ent');
          Dec(stackp);
          de_stack[stackp] := Byte(finchar);
          code := oldcode;
        end;

        { Walk back through table building string in reverse }
        while code >= 256 do begin
          Dec(stackp);
          de_stack[stackp] := SuffixOf(code);
          code := CodeInt(PrefixOf(code));
        end;
        finchar := Integer(SuffixOf(code));
        Dec(stackp);
        de_stack[stackp] := Byte(finchar);

        { Write string forwards }
        slen := HSIZE - stackp;
        if outpos + slen >= OBUFSIZ then begin
          repeat
            chunk := OBUFSIZ - outpos;
            if chunk > slen then chunk := slen;
            if chunk > 0 then begin
              Move(de_stack[stackp], decomp_outbuf[outpos], chunk);
              Inc(outpos,  chunk);
              Inc(stackp,  chunk);
              Dec(slen,    chunk);
            end;
            if outpos >= OBUFSIZ then begin
              fdout.WriteBuffer(decomp_outbuf[0], outpos);
              Inc(bytes_out, outpos);
              outpos := 0;
            end;
          until slen = 0;
        end else begin
          Move(de_stack[stackp], decomp_outbuf[outpos], slen);
          Inc(outpos, slen);
        end;

        { Add new entry to decode table }
        if free_ent < maxmaxcode then begin
          SetPrefix(free_ent, Word(oldcode));
          SetSuffix(free_ent, Byte(finchar));
          Inc(free_ent);
        end;

        oldcode := incode;
      end; { else }

      { Flush output buffer when full }
      if outpos >= OBUFSIZ then begin
        fdout.WriteBuffer(decomp_outbuf[0], outpos);
        Inc(bytes_out, outpos);
        outpos := 0;
      end;
    end; { while inbits > posbits }

    Inc(bytes_in, rsize);
  until rsize = 0;

  if outpos > 0 then begin
    fdout.WriteBuffer(decomp_outbuf[0], outpos);
    Inc(bytes_out, outpos);
  end;
end;

{ ═══════════════════════════════════════════════════════════════
  Main program
  ═══════════════════════════════════════════════════════════════ }

procedure Usage;
begin
  WriteLn('Usage:');
  WriteLn('  compress -c <input> <output>   LZW compress a file');
  WriteLn('  compress -d <input> <output>   LZW decompress a file');
end;

var
  mode, inPath, outPath : string;
  inStream, outStream   : TStream;
  doCompr               : Boolean;
begin
  inStream  := nil;
  outStream := nil;
  try
    if ParamCount <> 3 then begin
      Usage;
      Halt(1);
    end;

    mode    := ParamStr(1);
    inPath  := ParamStr(2);
    outPath := ParamStr(3);

    if (mode = '-c') or (mode = '--compress') then
      doCompr := True
    else if (mode = '-d') or (mode = '--decompress') then
      doCompr := False
    else begin
      Usage;
      Halt(1);
    end;

    inStream  := TFileStream.Create(inPath,  fmOpenRead  or fmShareDenyWrite);
    outStream := TFileStream.Create(outPath, fmCreate);

    if doCompr then
      DoCompress(inStream, outStream)
    else
      DoDecompress(inStream, outStream);

    FreeAndNil(inStream);
    FreeAndNil(outStream);
  except
    on E: Exception do begin
      FreeAndNil(inStream);
      FreeAndNil(outStream);
      WriteLn(ErrOutput, 'Error: ', E.Message);
      Halt(1);
    end;
  end;
end.
