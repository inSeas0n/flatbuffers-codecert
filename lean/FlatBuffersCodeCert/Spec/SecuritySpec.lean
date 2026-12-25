import Vendor.ConstellationCoreSingle

namespace FlatBuffersCodeCert.Spec.SecuritySpec

open ConstellationCore.Protocol
open ConstellationCore.BugCert

/-- P1/H1 (`FB01`, `PR #7018`/`#7438`/`Issue #8957`): Any accepted vtable start and
    size satisfies 2-byte alignment, even size, full buffer containment, and guarantees
    every even in-range field slot `[vtableo + field, vtableo + field + 2)` stays inside `bufLen`. -/
def VtableBoundsAlignSpec (chk : Nat → Nat → Nat → Bool) : Prop :=
  ∀ bufLen vtableo vsize : Nat,
    chk bufLen vtableo vsize = true →
    vtableo % 2 = 0 ∧
    vsize % 2 = 0 ∧
    vsize < bufLen ∧
    vtableo + vsize ≤ bufLen ∧
    (∀ field : Nat, field % 2 = 0 → field < vsize → vtableo + field + 2 ≤ bufLen)

/-- P1/H2 (`FB02`, `PR #7304`/`CVE-2026-116734` class): Accepted signed `soffset_t`
    table-to-vtable delta and unsigned `uoffset_t` forward offset forbid underflow,
    zero self-loops, 32-bit wrap-around, and out-of-bounds target pointers. -/
def OffsetNoWrapSpec (chk : Nat → Nat → Int → Nat → Nat → Bool) : Prop :=
  ∀ (bufLen tableo : Nat) (soff : Int) (start uoff : Nat),
    bufLen ≤ 2147483647 →
    start ≤ bufLen →
    chk bufLen tableo soff start uoff = true →
    (0 : Int) ≤ (tableo : Int) - soff ∧
    ((tableo : Int) - soff).toNat + 2 ≤ bufLen ∧
    0 < uoff ∧
    uoff < 2147483648 ∧
    start + uoff < bufLen ∧
    (start + uoff) % 4294967296 = start + uoff

/-- P2/H3 (`FB03`, `VerifyComplexity` DAG/cycle DoS): Operational reachability of the
    verifier complexity transition system keeps `depth ≤ maxDepth`, `numTables ≤ maxTables`,
    and never latches a ceiling violation. -/
def ComplexityCeilingSpec {S : Type} (depthOf maxDepthOf tablesOf maxTablesOf : S → Nat)
    (sys : TransSys (ObsState S)) : Prop :=
  ∀ st : ObsState S, Reachable sys st →
    depthOf st.core ≤ maxDepthOf st.core ∧
    tablesOf st.core ≤ maxTablesOf st.core ∧
    st.violated = false

/-- P2/H4 (`FB04`, `PR #7304`/`#7490`/`#9081` class): Division-guarded vector
    verification prevents 32-bit `4 + len * elemSize` multiplication wrap-around and
    enforces full vector byte-span containment inside `bufLen`. -/
def VectorMulBoundsSpec (chk : Nat → Nat → Nat → Nat → Nat → Bool) : Prop :=
  ∀ bufLen maxSize vecOff vecLen elemSize : Nat,
    bufLen ≤ maxSize →
    maxSize ≤ 2147483647 →
    chk bufLen maxSize vecOff vecLen elemSize = true →
    0 < elemSize ∧
    vecLen * elemSize < maxSize ∧
    4 + vecLen * elemSize < bufLen ∧
    vecOff + (4 + vecLen * elemSize) ≤ bufLen ∧
    (4 + vecLen * elemSize) % 4294967296 = 4 + vecLen * elemSize

/-- P3/H5 (`FB05`, `PR #9072`/`#7438`): Accepted FlatBuffers strings carry an in-bounds
    `0x00` terminator at `strOff + 4 + strLen`, and accepted FlexBuffers keys contain an
    in-bounds `0x00` byte within the scanned slice. -/
def NulStringKeySpec (chkStr : Nat → Nat → Nat → Nat → Bool)
    (chkKey : List Nat → Bool) : Prop :=
  (∀ bufLen strOff strLen termByte : Nat,
    chkStr bufLen strOff strLen termByte = true →
    strOff + 4 + strLen < bufLen ∧ termByte = 0) ∧
  (∀ bs : List Nat, chkKey bs = true → 0 ∈ bs)

/-- P3/H6 (`FB06`, `PR #6977`/`5a0c3366`/`d8b7041d`/`f8148b8d`): Accepted FlexBuffers
    references enforce minimum buffer size `≥ 3`, byte width in `{1,2,4,8}`, trailer room
    `bw + 2 ≤ bufLen`, in-bounds reference `refOff + bw ≤ bufLen`, valid type tag `< 37`,
    non-underflowing aligned indirect offset, depth `≤ 64`, `numVecs ≤ bufLen`, and
    reuse-tracker type consistency. -/
def FlexVerifierSpec (chk : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool) : Prop :=
  ∀ bufLen bw fbtType refOff relOff depth numVecs trackerExisting packedType : Nat,
    chk bufLen bw fbtType refOff relOff depth numVecs trackerExisting packedType = true →
    3 ≤ bufLen ∧
    (bw = 1 ∨ bw = 2 ∨ bw = 4 ∨ bw = 8) ∧
    bw + 2 ≤ bufLen ∧
    refOff + bw ≤ bufLen ∧
    fbtType < 37 ∧
    relOff ≤ refOff ∧
    relOff ≤ bufLen ∧
    (refOff - relOff) % bw = 0 ∧
    depth ≤ 64 ∧
    numVecs ≤ bufLen ∧
    (trackerExisting = 0 ∨ trackerExisting = packedType)

/-- P4/H7 (`FB07`, `PR #7440`/`#7957`/`#9196` class): Accepted root buffers satisfy
    `FLATBUFFERS_MIN_BUFFER_SIZE (12)`, size-prefix containment `prefixVal + 4 ≤ bufLen`,
    identifier header room, and non-zero non-negative in-bounds root offset. -/
def RootPrefixSpec (chk : Nat → Bool → Nat → Bool → Nat → Bool) : Prop :=
  ∀ (bufLen : Nat) (sizePrefixed : Bool) (prefixVal : Nat) (hasIdent : Bool) (rootOff : Nat),
    chk bufLen sizePrefixed prefixVal hasIdent rootOff = true →
    12 ≤ bufLen ∧
    0 < rootOff ∧
    rootOff < 2147483648 ∧
    ((sizePrefixed = false ∧ rootOff < bufLen ∧ (hasIdent = true → 8 ≤ bufLen)) ∨
     (sizePrefixed = true ∧ prefixVal + 4 ≤ bufLen ∧ 4 + rootOff < bufLen ∧
      (hasIdent = true → 12 ≤ bufLen)))

/-- P4/H8 (`FB08`, `e5fc3b16`/`PR #7883`/`#8591`): `vector_downward` allocation keeps
    `reserved` monotonic, preserves scratch/data disjointness (`newSize + scratch ≤ newRes`),
    and `PreAlign` aligns the resulting size modulo `align`; single-Finish rejects double finish. -/
def BuilderHeadroomSpec
    (allocStep : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat)
    {F : Type} (finishSys : TransSys (ObsState F)) : Prop :=
  (∀ oldRes oldSize oldScratch reqLen minAlign initSize align : Nat,
    oldSize + oldScratch ≤ oldRes →
    0 < minAlign →
    0 < initSize →
    0 < align →
    0 < reqLen →
    let r := allocStep oldRes oldSize oldScratch reqLen minAlign initSize align
    oldRes ≤ r.1 ∧ r.2.1 + oldScratch ≤ r.1 ∧ (r.2.1 + r.2.2) % align = 0) ∧
  (∀ st : ObsState F, Reachable finishSys st → st.violated = false)

/-- P1/M1 (Mutant): `VerifyTableStart` enforces 2-byte `vtableo` alignment in addition to
    2-byte header and full `vsize` bounds. -/
def VtableAlignMutantSpec (chk : Nat → Nat → Nat → Bool) : Prop :=
  ∀ bufLen vtableo vsize : Nat,
    chk bufLen vtableo vsize = true →
    vtableo % 2 = 0 ∧ vtableo + 2 ≤ bufLen ∧ vtableo + vsize ≤ bufLen

/-- P3/M2 (Mutant): `flexbuffers::Verifier::VerifyRef` (`FBT_STRING`) enforces `VerifyTerminator`
    bounds (`strLen + 1 < bufLen ∧ strOff + (strLen + 1) ≤ bufLen`). -/
def FlexStringTermSpec (chk : Nat → Nat → Nat → Bool) : Prop :=
  ∀ bufLen strOff strLen : Nat,
    chk bufLen strOff strLen = true →
    strLen + 1 < bufLen ∧ strOff + (strLen + 1) ≤ bufLen

/-- P5 (`FB10`): Anti-Goodhart Dual-TCB dominance — project-owned `Tier-1 <= 5%`
    strictly implies inclusive 5-strata `Tier-1 <= 5%` for any vendored canon size. -/
def AntiGoodhartDualTcbSpec (t1 ownedRest vendor : Nat) : Prop :=
  t1 * 20 ≤ t1 + ownedRest →
  t1 * 20 ≤ t1 + ownedRest + vendor

end FlatBuffersCodeCert.Spec.SecuritySpec
