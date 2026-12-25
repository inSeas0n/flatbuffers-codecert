import Vendor.ConstellationCoreSingle
import FlatBuffersCodeCert.Spec.VtableOffsetBounds
import FlatBuffersCodeCert.Spec.ComplexityVectorBounds
import FlatBuffersCodeCert.Spec.StringFlexVerifier
import FlatBuffersCodeCert.Spec.RootPrefixBuilder

namespace FlatBuffersCodeCert.Spec.VectorSchema

open ConstellationCore.BugCert
open ConstellationCore.CertComb
open FlatBuffersCodeCert.Spec.VtableOffsetBounds
open FlatBuffersCodeCert.Spec.ComplexityVectorBounds
open FlatBuffersCodeCert.Spec.StringFlexVerifier
open FlatBuffersCodeCert.Spec.RootPrefixBuilder

/-- Canonical golden vector row shared by Pure-Init Lean and the live C++17 ASan+UBSan oracle. -/
structure GoldenVector where
  vecId : String
  invariant : String
  p1 : Nat
  p2 : Nat
  p3 : Nat
  p4 : Nat
  p5 : Nat
  p6 : Nat
  p7 : Nat
  p8 : Nat
  p9 : Nat
  soff : Int
  flag1 : Bool
  flag2 : Bool
  bytes : List Nat
  expectedAccept : Bool
deriving DecidableEq, Repr

/-- Convert a `GoldenVector` into a `ConstellationCore.BugCert.ParityRow` for self-parity proofs. -/
def toSelfParityRow (idx : Nat) (v : GoldenVector) : ParityRow :=
  { rowId := idx, leanAccept := v.expectedAccept, implAccept := v.expectedAccept }

def mkH1 (vid : String) (bufLen tableo vtableo vsize : Nat) : GoldenVector :=
  { vecId := vid, invariant := "H1", p1 := bufLen, p2 := tableo, p3 := vtableo, p4 := vsize
    p5 := 0, p6 := 0, p7 := 0, p8 := 0, p9 := 0, soff := 0, flag1 := false, flag2 := false
    bytes := [], expectedAccept := fbVerifyVtableClean bufLen vtableo vsize }

def mkH2 (vid : String) (bufLen tableo : Nat) (soff : Int) (start uoff : Nat) : GoldenVector :=
  { vecId := vid, invariant := "H2", p1 := bufLen, p2 := tableo, p3 := start, p4 := uoff
    p5 := 0, p6 := 0, p7 := 0, p8 := 0, p9 := 0, soff := soff, flag1 := false, flag2 := false
    bytes := [], expectedAccept := fbVerifyOffsetsClean bufLen tableo soff start uoff }

def mkH3 (vid : String) (depth numTables maxDepth maxTables : Nat) : GoldenVector :=
  { vecId := vid, invariant := "H3", p1 := depth, p2 := numTables, p3 := maxDepth, p4 := maxTables
    p5 := 0, p6 := 0, p7 := 0, p8 := 0, p9 := 0, soff := 0, flag1 := false, flag2 := false
    bytes := [], expectedAccept := fbCheckComplexityClean depth numTables maxDepth maxTables }

def mkH4 (vid : String) (bufLen maxSize vecOff vecLen elemSize : Nat) : GoldenVector :=
  { vecId := vid, invariant := "H4", p1 := bufLen, p2 := maxSize, p3 := vecOff, p4 := vecLen
    p5 := elemSize, p6 := 0, p7 := 0, p8 := 0, p9 := 0, soff := 0, flag1 := false, flag2 := false
    bytes := [], expectedAccept := fbVerifyVectorClean bufLen maxSize vecOff vecLen elemSize }

def mkH5Str (vid : String) (bufLen strOff strLen termByte : Nat) : GoldenVector :=
  { vecId := vid, invariant := "H5", p1 := bufLen, p2 := strOff, p3 := strLen, p4 := termByte
    p5 := 0, p6 := 0, p7 := 0, p8 := 0, p9 := 0, soff := 0, flag1 := false, flag2 := false
    bytes := [], expectedAccept := fbVerifyStringClean bufLen strOff strLen termByte }

def mkH5Key (vid : String) (bs : List Nat) : GoldenVector :=
  { vecId := vid, invariant := "H5", p1 := bs.length, p2 := 0, p3 := 0, p4 := 0
    p5 := 0, p6 := 0, p7 := 0, p8 := 0, p9 := 0, soff := 0, flag1 := true, flag2 := false
    bytes := bs, expectedAccept := fbVerifyKeyClean bs }

def mkH6 (vid : String) (bufLen bw fbtType refOff relOff depth numVecs trk packed : Nat)
    (m1 m2 : Bool) : GoldenVector :=
  { vecId := vid, invariant := "H6", p1 := bufLen, p2 := bw, p3 := fbtType, p4 := refOff
    p5 := relOff, p6 := depth, p7 := numVecs, p8 := trk, p9 := packed
    soff := 0, flag1 := m1, flag2 := m2, bytes := []
    expectedAccept := fbVerifyFlexClean bufLen bw fbtType refOff relOff depth numVecs trk packed }

def mkH7 (vid : String) (bufLen : Nat) (sizePrefixed : Bool) (prefixVal : Nat)
    (hasIdent : Bool) (rootOff : Nat) : GoldenVector :=
  { vecId := vid, invariant := "H7", p1 := bufLen, p2 := prefixVal, p3 := rootOff, p4 := 0
    p5 := 0, p6 := 0, p7 := 0, p8 := 0, p9 := 0, soff := 0, flag1 := sizePrefixed, flag2 := hasIdent
    bytes := [], expectedAccept := fbVerifyRootClean bufLen sizePrefixed prefixVal hasIdent rootOff }

def mkH8 (vid : String) (oldRes oldSize oldScratch reqLen minAlign initSize align maxBufSize : Nat)
    (wasFinished sizePrefixed : Bool) : GoldenVector :=
  let alloc := fbBuilderAllocClean oldRes oldSize oldScratch reqLen minAlign initSize align
  { vecId := vid, invariant := "H8", p1 := oldRes, p2 := oldSize, p3 := oldScratch, p4 := reqLen
    p5 := minAlign, p6 := initSize, p7 := align, p8 := maxBufSize, p9 := alloc.1, soff := 0
    flag1 := wasFinished, flag2 := sizePrefixed, bytes := []
    expectedAccept := fbCheckBuilderClean oldRes oldSize oldScratch reqLen minAlign initSize align maxBufSize wasFinished }

def mkM1 (vid : String) (bufLen tableo vtableo vsize : Nat) : GoldenVector :=
  { vecId := vid, invariant := "M1", p1 := bufLen, p2 := tableo, p3 := vtableo, p4 := vsize
    p5 := 0, p6 := 0, p7 := 0, p8 := 0, p9 := 0, soff := 0, flag1 := false, flag2 := false
    bytes := [], expectedAccept := fbVerifyVtableAlignClean bufLen vtableo vsize }

def mkM2 (vid : String) (bufLen strOff strLen : Nat) : GoldenVector :=
  { vecId := vid, invariant := "M2", p1 := bufLen, p2 := strOff, p3 := strLen, p4 := 0
    p5 := 0, p6 := 0, p7 := 0, p8 := 0, p9 := 0, soff := 0, flag1 := false, flag2 := false
    bytes := [], expectedAccept := fbFlexStringTermClean bufLen strOff strLen }

/-- H1: 20 vectors (10 accept + 10 reject) for `VerifyTableStart` vtable bounds & even-size. -/
def h1Vectors : List GoldenVector :=
  [ mkH1 "H1_A01" 16 4 8 4,   mkH1 "H1_A02" 16 4 8 6,   mkH1 "H1_A03" 16 4 8 8,
    mkH1 "H1_A04" 20 4 0 4,   mkH1 "H1_A05" 24 4 8 12,  mkH1 "H1_A06" 24 4 16 8,
    mkH1 "H1_A07" 32 4 12 16, mkH1 "H1_A08" 48 4 20 24, mkH1 "H1_A09" 64 4 8 32,
    mkH1 "H1_A10" 128 4 16 64,
    mkH1 "H1_R01" 16 4 12 6,  mkH1 "H1_R02" 16 4 12 20, mkH1 "H1_R03" 16 4 8 10,
    mkH1 "H1_R04" 24 4 16 12, mkH1 "H1_R05" 32 4 24 16, mkH1 "H1_R06" 16 4 8 5,
    mkH1 "H1_R07" 24 4 8 7,   mkH1 "H1_R08" 16 4 0 16,  mkH1 "H1_R09" 16 4 16 4,
    mkH1 "H1_R10" 16 4 18 4 ]

/-- H2: 20 vectors (10 accept + 10 reject) for signed `soffset_t` delta & `uoffset_t` wrap-around. -/
def h2Vectors : List GoldenVector :=
  [ mkH2 "H2_A01" 32 8 8 16 4,    mkH2 "H2_A02" 32 8 (-4) 16 8,  mkH2 "H2_A03" 48 12 8 24 12,
    mkH2 "H2_A04" 48 12 (-8) 28 4, mkH2 "H2_A05" 64 16 16 32 16, mkH2 "H2_A06" 64 16 (-8) 40 20,
    mkH2 "H2_A07" 64 20 12 36 8,   mkH2 "H2_A08" 96 24 16 48 32, mkH2 "H2_A09" 128 32 24 64 60,
    mkH2 "H2_A10" 128 40 (-16) 80 44,
    mkH2 "H2_R01" 64 8 16 16 4,    mkH2 "H2_R02" 32 8 12 16 4,   mkH2 "H2_R03" 32 8 (-32) 16 4,
    mkH2 "H2_R04" 64 8 8 16 0,     mkH2 "H2_R05" 64 8 8 16 4294967280,
    mkH2 "H2_R06" 64 8 8 16 2147483648, mkH2 "H2_R07" 64 8 8 16 4294967295,
    mkH2 "H2_R08" 64 8 8 16 48,    mkH2 "H2_R09" 32 8 8 16 16,   mkH2 "H2_R10" 32 8 8 28 8 ]

/-- H3: 20 vectors (10 accept + 10 reject) for `VerifyComplexity` `max_depth` & `max_tables`. -/
def h3Vectors : List GoldenVector :=
  [ mkH3 "H3_A01" 0 0 64 1000,   mkH3 "H3_A02" 1 1 64 1000,   mkH3 "H3_A03" 2 10 64 100,
    mkH3 "H3_A04" 7 7 8 100,     mkH3 "H3_A05" 0 7 64 8,      mkH3 "H3_A06" 3 15 4 16,
    mkH3 "H3_A07" 15 31 16 32,   mkH3 "H3_A08" 31 63 32 64,   mkH3 "H3_A09" 63 63 64 100,
    mkH3 "H3_A10" 2 99 64 100,
    mkH3 "H3_R01" 64 64 64 1000, mkH3 "H3_R02" 8 8 8 100,     mkH3 "H3_R03" 4 10 4 100,
    mkH3 "H3_R04" 1 1 1 100,     mkH3 "H3_R05" 0 8 64 8,      mkH3 "H3_R06" 2 8 64 8,
    mkH3 "H3_R07" 2 16 64 16,    mkH3 "H3_R08" 0 32 64 32,    mkH3 "H3_R09" 3 64 64 64,
    mkH3 "H3_R10" 8 16 8 16 ]

/-- H4: 20 vectors (10 accept + 10 reject) for `VerifyVectorOrString` `len * elem_size` bounds. -/
def h4Vectors : List GoldenVector :=
  [ mkH4 "H4_A01" 64 2147483647 4 1 1,   mkH4 "H4_A02" 64 2147483647 4 4 4,
    mkH4 "H4_A03" 64 2147483647 8 5 8,   mkH4 "H4_A04" 64 2147483647 0 7 8,
    mkH4 "H4_A05" 80 2147483647 16 3 16, mkH4 "H4_A06" 128 2147483647 4 10 8,
    mkH4 "H4_A07" 128 2147483647 8 3 32, mkH4 "H4_A08" 256 2147483647 0 62 4,
    mkH4 "H4_A09" 64 1024 4 10 2,        mkH4 "H4_A10" 64 2147483647 4 0 8,
    mkH4 "H4_R01" 64 2147483647 8 536870913 8,  mkH4 "H4_R02" 64 2147483647 8 1073741825 4,
    mkH4 "H4_R03" 64 2147483647 8 268435457 16, mkH4 "H4_R04" 64 2147483647 8 2147483649 2,
    mkH4 "H4_R05" 64 2147483647 8 8 8,          mkH4 "H4_R06" 64 2147483647 0 15 4,
    mkH4 "H4_R07" 64 2147483647 16 12 4,        mkH4 "H4_R08" 64 128 4 16 8,
    mkH4 "H4_R09" 64 2147483647 2 2 4,          mkH4 "H4_R10" 32 2147483647 4 7 4 ]

/-- H5: 20 vectors (10 accept + 10 reject) split across `VerifyString` (10) & FlexBuffers `VerifyKey` (10). -/
def h5Vectors : List GoldenVector :=
  [ mkH5Str "H5_A01" 32 4 0 0,   mkH5Str "H5_A02" 32 4 5 0,   mkH5Str "H5_A03" 32 4 23 0,
    mkH5Str "H5_A04" 64 8 16 0,  mkH5Str "H5_A05" 64 12 47 0,
    mkH5Key "H5_A06" [0],        mkH5Key "H5_A07" [97, 0],    mkH5Key "H5_A08" [102, 98, 0],
    mkH5Key "H5_A09" [107, 101, 121, 0], mkH5Key "H5_A10" [65, 66, 67, 68, 0],
    mkH5Str "H5_R01" 32 4 5 65,  mkH5Str "H5_R02" 32 4 24 0,  mkH5Str "H5_R03" 32 4 28 0,
    mkH5Str "H5_R04" 32 12 16 65, mkH5Str "H5_R05" 32 2 4 0,
    mkH5Key "H5_R06" [65],       mkH5Key "H5_R07" [65, 66],   mkH5Key "H5_R08" [65, 66, 67],
    mkH5Key "H5_R09" [120, 121, 122, 123], mkH5Key "H5_R10" [78, 79, 78, 85, 76] ]

/-- H6: 20 wire-realizable vectors (10 accept + 10 reject) across 4 structural modes
    `(flag1, flag2)`: `(false,false)` raw FlexBuffer, `(false,true)` nested depth,
    `(true,false)` reuse-tracker alias, `(true,true)` shared vector DAG. -/
def h6Vectors : List GoldenVector :=
  [ mkH6 "H6_A01" 16 1 1 13 0 1 1 0 4 false false,
    mkH6 "H6_A02" 16 2 1 12 0 1 1 0 5 false false,
    mkH6 "H6_A03" 18 4 2 12 0 1 1 0 10 false false,
    mkH6 "H6_A04" 26 8 3 16 0 1 1 0 15 false false,
    mkH6 "H6_A05" 16 1 6 13 5 1 1 0 24 false false,
    mkH6 "H6_A06" 18 4 6 12 4 1 1 0 26 false false,
    mkH6 "H6_A07" 11 1 10 8 4 2 3 100 100 true false,
    mkH6 "H6_A08" 13 1 10 10 2 4 4 0 40 false true,
    mkH6 "H6_A09" 25 1 10 22 2 8 8 0 40 false true,
    mkH6 "H6_A10" 193 1 10 190 2 64 64 0 40 false true,
    mkH6 "H6_R01" 2 1 1 0 0 1 1 0 4 false false,
    mkH6 "H6_R02" 9 8 1 0 0 1 1 0 7 false false,
    mkH6 "H6_R03" 16 3 1 11 0 1 1 0 4 false false,
    mkH6 "H6_R04" 16 16 1 0 0 1 1 0 4 false false,
    mkH6 "H6_R05" 16 1 37 13 0 1 1 0 148 false false,
    mkH6 "H6_R06" 39 1 10 36 4 8 255 0 40 true true,
    mkH6 "H6_R07" 16 1 6 13 14 1 1 0 24 false false,
    mkH6 "H6_R08" 16 4 6 10 1 1 1 0 26 false false,
    mkH6 "H6_R09" 196 1 10 193 2 65 65 0 40 false true,
    mkH6 "H6_R10" 11 1 10 8 4 2 3 100 48 true false ]

/-- H7: 20 vectors (10 accept + 10 reject) for `VerifyBufferFromStart` & `VerifySizePrefixedBuffer`. -/
def h7Vectors : List GoldenVector :=
  [ mkH7 "H7_A01" 12 false 0 false 4,  mkH7 "H7_A02" 16 false 0 false 8,
    mkH7 "H7_A03" 20 false 0 true 8,   mkH7 "H7_A04" 24 false 0 true 12,
    mkH7 "H7_A05" 32 false 0 false 16, mkH7 "H7_A06" 16 true 12 false 4,
    mkH7 "H7_A07" 24 true 20 false 8,  mkH7 "H7_A08" 24 true 20 true 8,
    mkH7 "H7_A09" 32 true 28 true 12,  mkH7 "H7_A10" 64 true 60 true 16,
    mkH7 "H7_R01" 8 false 0 false 4,   mkH7 "H7_R02" 10 false 0 false 4,
    mkH7 "H7_R03" 11 false 0 false 4,  mkH7 "H7_R04" 11 true 7 false 4,
    mkH7 "H7_R05" 24 true 4096 false 8, mkH7 "H7_R06" 24 true 21 false 8,
    mkH7 "H7_R07" 24 true 24 true 8,   mkH7 "H7_R08" 24 false 0 false 0,
    mkH7 "H7_R09" 24 false 0 false 2147483648, mkH7 "H7_R10" 24 false 0 false 24 ]

/-- H8: 20 vectors (10 accept + 10 reject) for `vector_downward` exact capacity (`p9`),
    `max_size_` ceiling (`p8`), `PreAlign`, & parameterized single-Finish (`flag1`, `flag2`). -/
def h8Vectors : List GoldenVector :=
  [ mkH8 "H8_A01" 64 16 8 8 8 64 4 2147483647 false false,
    mkH8 "H8_A02" 64 40 16 16 8 64 8 2147483647 false false,
    mkH8 "H8_A03" 64 32 16 16 8 64 16 2147483647 false false,
    mkH8 "H8_A04" 64 48 16 8 8 64 8 2147483647 false false,
    mkH8 "H8_A05" 128 64 32 40 8 128 32 2147483647 false false,
    mkH8 "H8_A06" 0 0 0 12 8 64 4 2147483647 false false,
    mkH8 "H8_A07" 64 20 12 4 8 64 1 2147483647 false false,
    mkH8 "H8_A08" 64 20 12 6 8 64 2 2147483647 false false,
    mkH8 "H8_A09" 128 100 20 32 8 128 8 2147483647 false false,
    mkH8 "H8_A10" 256 128 64 96 16 256 16 2147483647 false false,
    mkH8 "H8_R01" 64 16 8 8 8 64 8 2147483647 true false,
    mkH8 "H8_R02" 64 40 16 16 8 64 4 2147483647 true true,
    mkH8 "H8_R03" 128 32 16 8 8 128 16 2147483647 true false,
    mkH8 "H8_R04" 64 8 0 4 8 64 2 2147483647 true true,
    mkH8 "H8_R05" 256 64 16 16 16 256 32 2147483647 true false,
    mkH8 "H8_R06" 64 64 8 8 8 64 8 64 false false,
    mkH8 "H8_R07" 64 72 4 8 8 64 4 64 false false,
    mkH8 "H8_R08" 128 128 16 16 8 128 16 128 false false,
    mkH8 "H8_R09" 128 144 8 12 8 128 8 128 false false,
    mkH8 "H8_R10" 256 256 32 16 16 256 16 256 false false ]

/-- M1: 20 vectors (10 accept + 10 reject) for `VerifyTableStart` 2-byte `vtableo` alignment. -/
def m1Vectors : List GoldenVector :=
  [ mkM1 "M1_A01" 32 4 8 4,   mkM1 "M1_A02" 32 4 10 4,  mkM1 "M1_A03" 32 4 12 6,
    mkM1 "M1_A04" 32 4 14 8,  mkM1 "M1_A05" 32 4 16 8,  mkM1 "M1_A06" 48 4 18 10,
    mkM1 "M1_A07" 48 4 20 12, mkM1 "M1_A08" 48 4 22 14, mkM1 "M1_A09" 64 4 24 16,
    mkM1 "M1_A10" 64 4 26 18,
    mkM1 "M1_R01" 32 4 9 4,   mkM1 "M1_R02" 32 4 11 4,  mkM1 "M1_R03" 32 4 13 4,
    mkM1 "M1_R04" 32 4 15 4,  mkM1 "M1_R05" 32 4 17 6,  mkM1 "M1_R06" 48 4 19 6,
    mkM1 "M1_R07" 48 4 21 8,  mkM1 "M1_R08" 48 4 23 8,  mkM1 "M1_R09" 64 4 25 10,
    mkM1 "M1_R10" 64 4 27 12 ]

/-- M2: 20 vectors (10 accept + 10 reject) for FlexBuffers `FBT_STRING` `VerifyTerminator`. -/
def m2Vectors : List GoldenVector :=
  [ mkM2 "M2_A01" 16 1 5,  mkM2 "M2_A02" 16 1 11, mkM2 "M2_A03" 16 2 10,
    mkM2 "M2_A04" 20 1 15, mkM2 "M2_A05" 20 4 12, mkM2 "M2_A06" 24 1 19,
    mkM2 "M2_A07" 24 6 14, mkM2 "M2_A08" 32 1 27, mkM2 "M2_A09" 32 4 24,
    mkM2 "M2_A10" 32 8 20,
    mkM2 "M2_R01" 8 1 7,   mkM2 "M2_R02" 12 2 10, mkM2 "M2_R03" 16 4 12,
    mkM2 "M2_R04" 20 5 15, mkM2 "M2_R05" 24 6 18, mkM2 "M2_R06" 32 8 24,
    mkM2 "M2_R07" 8 2 7,   mkM2 "M2_R08" 12 4 10, mkM2 "M2_R09" 16 8 10,
    mkM2 "M2_R10" 20 10 15 ]

/-- Complete deterministic suite of 200 golden vectors across all 10 slots (`H1–H8`, `M1–M2`). -/
def allGoldenVectors : List GoldenVector :=
  h1Vectors ++ h2Vectors ++ h3Vectors ++ h4Vectors ++ h5Vectors ++
  h6Vectors ++ h7Vectors ++ h8Vectors ++ m1Vectors ++ m2Vectors

/-- Count accepted vectors structurally. -/
def countAccept : List GoldenVector → Nat
  | [] => 0
  | v :: rest => (match v.expectedAccept with | true => 1 | false => 0) + countAccept rest

/-- Count rejected vectors structurally. -/
def countReject : List GoldenVector → Nat
  | [] => 0
  | v :: rest => (match v.expectedAccept with | false => 1 | true => 0) + countReject rest

private theorem fb_countAccept_append (xs ys : List GoldenVector) :
    countAccept (xs ++ ys) = countAccept xs + countAccept ys := by
  induction xs with
  | nil =>
    show countAccept ys = 0 + countAccept ys
    rw [Nat.zero_add]
  | cons hd tl ih =>
    show (match hd.expectedAccept with | true => 1 | false => 0) + countAccept (tl ++ ys) =
         ((match hd.expectedAccept with | true => 1 | false => 0) + countAccept tl) + countAccept ys
    rw [ih, Nat.add_assoc]

private theorem fb_countReject_append (xs ys : List GoldenVector) :
    countReject (xs ++ ys) = countReject xs + countReject ys := by
  induction xs with
  | nil =>
    show countReject ys = 0 + countReject ys
    rw [Nat.zero_add]
  | cons hd tl ih =>
    show (match hd.expectedAccept with | false => 1 | true => 0) + countReject (tl ++ ys) =
         ((match hd.expectedAccept with | false => 1 | true => 0) + countReject tl) + countReject ys
    rw [ih, Nat.add_assoc]

private theorem fb_h1_len : h1Vectors.length = 20 := rfl
private theorem fb_h2_len : h2Vectors.length = 20 := rfl
private theorem fb_h3_len : h3Vectors.length = 20 := rfl
private theorem fb_h4_len : h4Vectors.length = 20 := rfl
private theorem fb_h5_len : h5Vectors.length = 20 := rfl
private theorem fb_h6_len : h6Vectors.length = 20 := rfl
private theorem fb_h7_len : h7Vectors.length = 20 := rfl
private theorem fb_h8_len : h8Vectors.length = 20 := rfl
private theorem fb_m1_len : m1Vectors.length = 20 := rfl
private theorem fb_m2_len : m2Vectors.length = 20 := rfl

private theorem fb_h1_acc : countAccept h1Vectors = 10 := rfl
private theorem fb_h2_acc : countAccept h2Vectors = 10 := rfl
private theorem fb_h3_acc : countAccept h3Vectors = 10 := rfl
private theorem fb_h4_acc : countAccept h4Vectors = 10 := rfl
private theorem fb_h5_acc : countAccept h5Vectors = 10 := rfl
private theorem fb_h6_acc : countAccept h6Vectors = 10 := rfl
private theorem fb_h7_acc : countAccept h7Vectors = 10 := rfl
private theorem fb_h8_acc : countAccept h8Vectors = 10 := rfl
private theorem fb_m1_acc : countAccept m1Vectors = 10 := rfl
private theorem fb_m2_acc : countAccept m2Vectors = 10 := rfl

private theorem fb_h1_rej : countReject h1Vectors = 10 := rfl
private theorem fb_h2_rej : countReject h2Vectors = 10 := rfl
private theorem fb_h3_rej : countReject h3Vectors = 10 := rfl
private theorem fb_h4_rej : countReject h4Vectors = 10 := rfl
private theorem fb_h5_rej : countReject h5Vectors = 10 := rfl
private theorem fb_h6_rej : countReject h6Vectors = 10 := rfl
private theorem fb_h7_rej : countReject h7Vectors = 10 := rfl
private theorem fb_h8_rej : countReject h8Vectors = 10 := rfl
private theorem fb_m1_rej : countReject m1Vectors = 10 := rfl
private theorem fb_m2_rej : countReject m2Vectors = 10 := rfl

/-- Exact length certificate: `allGoldenVectors.length = 200` (20 per slot × 10 slots). -/
theorem allGoldenVectors_length : allGoldenVectors.length = 200 := by
  unfold allGoldenVectors
  repeat rw [List.length_append]
  rw [fb_h1_len, fb_h2_len, fb_h3_len, fb_h4_len, fb_h5_len,
      fb_h6_len, fb_h7_len, fb_h8_len, fb_m1_len, fb_m2_len]

/-- Exact balance certificate: 100 accepted golden vectors across all 10 slots. -/
theorem allGoldenVectors_accept_count : countAccept allGoldenVectors = 100 := by
  unfold allGoldenVectors
  repeat rw [fb_countAccept_append]
  rw [fb_h1_acc, fb_h2_acc, fb_h3_acc, fb_h4_acc, fb_h5_acc,
      fb_h6_acc, fb_h7_acc, fb_h8_acc, fb_m1_acc, fb_m2_acc]

/-- Exact balance certificate: 100 rejected golden vectors across all 10 slots. -/
theorem allGoldenVectors_reject_count : countReject allGoldenVectors = 100 := by
  unfold allGoldenVectors
  repeat rw [fb_countReject_append]
  rw [fb_h1_rej, fb_h2_rej, fb_h3_rej, fb_h4_rej, fb_h5_rej,
      fb_h6_rej, fb_h7_rej, fb_h8_rej, fb_m1_rej, fb_m2_rej]

/-- Build indexed `ParityRow` list matching Lean verdicts against themselves (structural baseline). -/
def buildSelfParityRows : Nat → List GoldenVector → List ParityRow
  | _, [] => []
  | idx, v :: rest => toSelfParityRow idx v :: buildSelfParityRows (idx + 1) rest

theorem buildSelfParityRows_length : ∀ (idx : Nat) (vs : List GoldenVector),
    (buildSelfParityRows idx vs).length = vs.length
  | _, [] => rfl
  | idx, _ :: rest => congrArg Nat.succ (buildSelfParityRows_length (idx + 1) rest)

theorem buildSelfParityRows_allMatch : ∀ (idx : Nat) (vs : List GoldenVector),
    allParityMatch (buildSelfParityRows idx vs) = true
  | _, [] => rfl
  | idx, v :: rest => by
    show (parityRowOk (toSelfParityRow idx v) && allParityMatch (buildSelfParityRows (idx + 1) rest)) = true
    have hhd : parityRowOk (toSelfParityRow idx v) = true :=
      parityRowOk_complete (toSelfParityRow idx v) rfl
    rw [hhd, buildSelfParityRows_allMatch (idx + 1) rest]
    rfl

/-- `ConstellationCore.BugCert.countParityMatches_eq_length_of_allMatch` applied to all 200 vectors. -/
theorem allGoldenVectors_self_parity_200 :
    countParityMatches (buildSelfParityRows 0 allGoldenVectors) = 200 := by
  have h1 := countParityMatches_eq_length_of_allMatch
    (buildSelfParityRows 0 allGoldenVectors)
    (buildSelfParityRows_allMatch 0 allGoldenVectors)
  rw [h1, buildSelfParityRows_length 0 allGoldenVectors, allGoldenVectors_length]

end FlatBuffersCodeCert.Spec.VectorSchema
