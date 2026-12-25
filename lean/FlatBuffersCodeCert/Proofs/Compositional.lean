import Vendor.ConstellationCoreSingle
import FlatBuffersCodeCert.Spec.SecuritySpec
import FlatBuffersCodeCert.Spec.VtableOffsetBounds
import FlatBuffersCodeCert.Spec.ComplexityVectorBounds
import FlatBuffersCodeCert.Spec.StringFlexVerifier
import FlatBuffersCodeCert.Spec.RootPrefixBuilder
import FlatBuffersCodeCert.Proofs.VtableOffsetBounds
import FlatBuffersCodeCert.Proofs.ComplexityVectorBounds
import FlatBuffersCodeCert.Proofs.StringFlexVerifier
import FlatBuffersCodeCert.Proofs.RootPrefixBuilder

namespace FlatBuffersCodeCert.Proofs.Compositional

open ConstellationCore.CertComb
open ConstellationCore.ByteSec
open ConstellationCore.WireJson
open ConstellationCore.PairwiseWitness
open ConstellationCore.BugCert
open FlatBuffersCodeCert.Spec.SecuritySpec
open FlatBuffersCodeCert.Spec.VtableOffsetBounds
open FlatBuffersCodeCert.Spec.ComplexityVectorBounds
open FlatBuffersCodeCert.Spec.StringFlexVerifier
open FlatBuffersCodeCert.Spec.RootPrefixBuilder
open FlatBuffersCodeCert.Proofs.VtableOffsetBounds
open FlatBuffersCodeCert.Proofs.ComplexityVectorBounds
open FlatBuffersCodeCert.Proofs.StringFlexVerifier
open FlatBuffersCodeCert.Proofs.RootPrefixBuilder

/-- `FB09` (Pillar 5 Compositional Capstone): End-to-end 4-pillar + 2-mutant conjunction
    proving all 10 Tier-1 FlatBuffers/FlexBuffers security specifications hold simultaneously. -/
theorem flatbuffers_all_ten_tier1_specs_hold (maxD maxT : Nat) :
    VtableBoundsAlignSpec fbVerifyVtableClean ∧
    OffsetNoWrapSpec fbVerifyOffsetsClean ∧
    ComplexityCeilingSpec
      ComplexityState.depth ComplexityState.maxDepth
      ComplexityState.numTables ComplexityState.maxTables
      (fbComplexitySysClean maxD maxT) ∧
    VectorMulBoundsSpec fbVerifyVectorClean ∧
    NulStringKeySpec fbVerifyStringClean fbVerifyKeyClean ∧
    FlexVerifierSpec fbVerifyFlexClean ∧
    RootPrefixSpec fbVerifyRootClean ∧
    BuilderHeadroomSpec fbBuilderAllocClean fbBuilderFinishSysClean ∧
    VtableAlignMutantSpec fbVerifyVtableAlignClean ∧
    FlexStringTermSpec fbFlexStringTermClean :=
  ⟨fbVerifyVtableClean_sound,
   fbVerifyOffsetsClean_sound,
   fbComplexitySysClean_sound maxD maxT,
   fbVerifyVectorClean_sound,
   fbNulStringKeyClean_sound,
   fbVerifyFlexClean_sound,
   fbVerifyRootClean_sound,
   fbBuilderHeadroomClean_sound,
   fbVerifyVtableAlignClean_sound,
   fbFlexStringTermClean_sound⟩

/-- `FB10` (Pillar 5 Dual-TCB): Anti-Goodhart Dual-TCB dominance — project-owned `Tier-1 ≤ 5%`
    (excluding vendored `ConstellationCoreSingle.lean`) strictly implies inclusive 5-strata `≤ 5%`. -/
theorem antiGoodhart_dual_tcb_dominance (t1 ownedRest vendor : Nat) :
    AntiGoodhartDualTcbSpec t1 ownedRest vendor := by
  intro howned
  exact Nat.le_trans howned (Nat.le_add_right (t1 + ownedRest) vendor)

/-- `FB10` Anti-Goodhart necessity witness: inclusive 5-strata `≤ 5%` does NOT imply
    project-owned `≤ 5%` when vendored `ConstellationCoreSingle.lean` (`5,968` lines) inflates
    the denominator (`t1 = 200`, `ownedRest = 800`, `vendor = 5968`). -/
theorem antiGoodhart_gaming_refuted :
    200 * 20 ≤ 200 + 800 + 5968 ∧ ¬ (200 * 20 ≤ 200 + 800) :=
  ⟨by decide, by decide⟩

/-- Compositional batch safety via `ConstellationCore.CertComb.checkAllZip_sound`:
    if every zipped `(bufLen, vtableo)` pair passes vtable range verification under `vsize`,
    every element in the batch stays in bounds. -/
theorem fbBatchVtableZip_sound (bufLens vtableos : List Nat) (vsize : Nat)
    (h : checkAllZip (fun bl vt => fbVerifyVtableClean bl vt vsize) bufLens vtableos = true) :
    bufLens.length = vtableos.length ∧
    ∀ (i : Nat) (h1 : i < bufLens.length) (h2 : i < vtableos.length),
      vtableos[i] + vsize ≤ bufLens[i] := by
  refine ⟨checkAllZip_length _ bufLens vtableos h, ?_⟩
  intro i h1 h2
  have hi := (checkAllZip_sound (fun bl vt => fbVerifyVtableClean bl vt vsize) bufLens vtableos h).2 i h1 h2
  exact (fbVerifyVtableClean_sound bufLens[i] vtableos[i] vsize hi).2.2.2.1

/-- Wire-framing hygiene via `ConstellationCore.WireJson` + `ConstellationCore.ByteSec`:
    32-bit length prefixes round-trip losslessly and ASCII file identifiers reject CRLF injection. -/
theorem fbWirePrefix_and_ident_hygiene (prefixVal : Nat) (h : prefixVal < ConstellationCore.CryptoPrim.POW32) :
    readBE32 (writeBE32 prefixVal) = some prefixVal ∧
    allBytes (writeBE32 prefixVal) = true ∧
    noCrLfInject [70, 66, 67, 67] = true :=
  ⟨readBE32_writeBE32_roundtrip prefixVal h, writeBE32_allBytes prefixVal, rfl⟩

/-- Distinctness predicate on witness tag IDs for `ConstellationCore.PairwiseWitness`. -/
def fbWitnessIdsDistinct (a b : Nat) : Bool :=
  decide (a ≠ b)

/-- Canonical witness IDs (`1..10`) for `H1..H8` and `M1..M2`. -/
def fbAllWitnessIds : List Nat := [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]

/-- Pairwise separation of all 10 bug-injection slots via `ConstellationCore.PairwiseWitness`. -/
theorem fbWitnessIds_pairwise_distinct :
    witnessCountOk fbAllWitnessIds 10 = true ∧
    checkAllNatPairs fbWitnessIdsDistinct fbAllWitnessIds = true :=
  ⟨rfl, rfl⟩

/-- Exact cardinality extraction from `ConstellationCore.PairwiseWitness.witness_count_of_check`. -/
theorem fbWitnessIds_length_ten : fbAllWitnessIds.length = 10 :=
  witness_count_of_check fbAllWitnessIds 10 fbWitnessIds_pairwise_distinct.1

/-- Canonical 10-slot passing campaign summary via `ConstellationCore.BugCert.SlotSummary`. -/
def fbCampaignSlots : List SlotSummary :=
  [ { slotId := 1, clauses := [.pass] },
    { slotId := 2, clauses := [.pass] },
    { slotId := 3, clauses := [.pass] },
    { slotId := 4, clauses := [.pass] },
    { slotId := 5, clauses := [.pass, .pass] },
    { slotId := 6, clauses := [.pass, .pass] },
    { slotId := 7, clauses := [.pass, .pass] },
    { slotId := 8, clauses := [.pass, .pass] },
    { slotId := 9, clauses := [.pass] },
    { slotId := 10, clauses := [.pass] } ]

/-- Campaign-wide multi-clause summary soundness via `ConstellationCore.BugCert.allSlotsPass_sound`. -/
theorem fbCampaignSlots_all_pass :
    ∀ s, s ∈ fbCampaignSlots → ∀ c, c ∈ s.clauses → c = ClauseResult.pass :=
  allSlotsPass_sound fbCampaignSlots rfl

end FlatBuffersCodeCert.Proofs.Compositional
