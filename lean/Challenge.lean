import FlatBuffersCodeCert

namespace FlatBuffersCodeCert.Challenge

open FlatBuffersCodeCert.Spec.SecuritySpec
open FlatBuffersCodeCert.Spec.VtableOffsetBounds
open FlatBuffersCodeCert.Spec.ComplexityVectorBounds
open FlatBuffersCodeCert.Spec.StringFlexVerifier
open FlatBuffersCodeCert.Spec.RootPrefixBuilder
open FlatBuffersCodeCert.Spec.VectorSchema
open FlatBuffersCodeCert.Proofs.VtableOffsetBounds
open FlatBuffersCodeCert.Proofs.ComplexityVectorBounds
open FlatBuffersCodeCert.Proofs.StringFlexVerifier
open FlatBuffersCodeCert.Proofs.RootPrefixBuilder
open FlatBuffersCodeCert.Proofs.Compositional
open FlatBuffersCodeCert.BugInjection

-- Headline theorem restatements (Palomar Challenge.lean)
example : VtableBoundsAlignSpec fbVerifyVtableClean := fbVerifyVtableClean_sound
example : OffsetNoWrapSpec fbVerifyOffsetsClean := fbVerifyOffsetsClean_sound
example (maxD maxT : Nat) :
    ComplexityCeilingSpec
      ComplexityState.depth ComplexityState.maxDepth
      ComplexityState.numTables ComplexityState.maxTables
      (fbComplexitySysClean maxD maxT) := fbComplexitySysClean_sound maxD maxT
example : VectorMulBoundsSpec fbVerifyVectorClean := fbVerifyVectorClean_sound
example : NulStringKeySpec fbVerifyStringClean fbVerifyKeyClean := fbNulStringKeyClean_sound
example : FlexVerifierSpec fbVerifyFlexClean := fbVerifyFlexClean_sound
example : RootPrefixSpec fbVerifyRootClean := fbVerifyRootClean_sound
example : BuilderHeadroomSpec fbBuilderAllocClean fbBuilderFinishSysClean := fbBuilderHeadroomClean_sound
example : VtableAlignMutantSpec fbVerifyVtableAlignClean := fbVerifyVtableAlignClean_sound
example : FlexStringTermSpec fbFlexStringTermClean := fbFlexStringTermClean_sound
example (maxD maxT : Nat) :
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
  flatbuffers_all_ten_tier1_specs_hold maxD maxT
example (t1 r v : Nat) : AntiGoodhartDualTcbSpec t1 r v := antiGoodhart_dual_tcb_dominance t1 r v
example : allGoldenVectors.length = 200 := allGoldenVectors_length
example : countAccept allGoldenVectors = 100 := allGoldenVectors_accept_count
example : countReject allGoldenVectors = 100 := allGoldenVectors_reject_count
example : ¬ VtableBoundsAlignSpec fbVerifyVtableReverted := Historical.H1.buggy_not_safe
example : ¬ OffsetNoWrapSpec fbVerifyOffsetsReverted := Historical.H2.buggy_not_safe
example :
    ¬ ComplexityCeilingSpec
        ComplexityState.depth ComplexityState.maxDepth
        ComplexityState.numTables ComplexityState.maxTables
        (fbComplexitySysReverted Historical.H3.h3MaxDepth Historical.H3.h3MaxTables) :=
  Historical.H3.buggy_not_safe
example : ¬ VectorMulBoundsSpec fbVerifyVectorReverted := Historical.H4.buggy_not_safe
example : ¬ NulStringKeySpec fbVerifyStringReverted fbVerifyKeyReverted := Historical.H5.buggy_not_safe
example : ¬ FlexVerifierSpec fbVerifyFlexReverted := Historical.H6.buggy_not_safe
example : ¬ RootPrefixSpec fbVerifyRootReverted := Historical.H7.buggy_not_safe
example : ¬ BuilderHeadroomSpec fbBuilderAllocReverted fbBuilderFinishSysReverted := Historical.H8.buggy_not_safe
example : ¬ VtableAlignMutantSpec fbVerifyVtableAlignMutant := Mutants.M1.buggy_not_safe
example : ¬ FlexStringTermSpec fbFlexStringTermMutant := Mutants.M2.buggy_not_safe

end FlatBuffersCodeCert.Challenge

/-- info: 'FlatBuffersCodeCert.Proofs.VtableOffsetBounds.fbVerifyVtableClean_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.Proofs.VtableOffsetBounds.fbVerifyVtableClean_sound

/-- info: 'FlatBuffersCodeCert.Proofs.VtableOffsetBounds.fbVerifyVtableAlignClean_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.Proofs.VtableOffsetBounds.fbVerifyVtableAlignClean_sound

/-- info: 'FlatBuffersCodeCert.Proofs.VtableOffsetBounds.fbVtableField_subwindow_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.Proofs.VtableOffsetBounds.fbVtableField_subwindow_safe

/-- info: 'FlatBuffersCodeCert.Proofs.VtableOffsetBounds.fbTableVtableSubwindowOk_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.Proofs.VtableOffsetBounds.fbTableVtableSubwindowOk_sound

/-- info: 'FlatBuffersCodeCert.Proofs.VtableOffsetBounds.fbVerifyOffsetsClean_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.Proofs.VtableOffsetBounds.fbVerifyOffsetsClean_sound

/-- info: 'FlatBuffersCodeCert.Proofs.ComplexityVectorBounds.fbComplexitySysClean_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.Proofs.ComplexityVectorBounds.fbComplexitySysClean_sound

/-- info: 'FlatBuffersCodeCert.Proofs.ComplexityVectorBounds.fbComplexitySysClean_tables_mono' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.Proofs.ComplexityVectorBounds.fbComplexitySysClean_tables_mono

/-- info: 'FlatBuffersCodeCert.Proofs.ComplexityVectorBounds.fbCheckComplexityClean_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.Proofs.ComplexityVectorBounds.fbCheckComplexityClean_sound

/-- info: 'FlatBuffersCodeCert.Proofs.ComplexityVectorBounds.fbVerifyVectorClean_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.Proofs.ComplexityVectorBounds.fbVerifyVectorClean_sound

/-- info: 'FlatBuffersCodeCert.Proofs.StringFlexVerifier.fbVerifyKeyClean_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.Proofs.StringFlexVerifier.fbVerifyKeyClean_sound

/-- info: 'FlatBuffersCodeCert.Proofs.StringFlexVerifier.fbNulStringKeyClean_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.Proofs.StringFlexVerifier.fbNulStringKeyClean_sound

/-- info: 'FlatBuffersCodeCert.Proofs.StringFlexVerifier.fbFlexByteWidthValid_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.Proofs.StringFlexVerifier.fbFlexByteWidthValid_sound

/-- info: 'FlatBuffersCodeCert.Proofs.StringFlexVerifier.fbVerifyFlexClean_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.Proofs.StringFlexVerifier.fbVerifyFlexClean_sound

/-- info: 'FlatBuffersCodeCert.Proofs.StringFlexVerifier.fbFlexStringTermClean_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.Proofs.StringFlexVerifier.fbFlexStringTermClean_sound

/-- info: 'FlatBuffersCodeCert.Proofs.RootPrefixBuilder.fbVerifyRootClean_sound' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.Proofs.RootPrefixBuilder.fbVerifyRootClean_sound

/-- info: 'FlatBuffersCodeCert.Proofs.RootPrefixBuilder.fbSizePrefix_partition_safe' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.Proofs.RootPrefixBuilder.fbSizePrefix_partition_safe

/-- info: 'FlatBuffersCodeCert.Proofs.RootPrefixBuilder.fbBuilderFinishSysClean_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.Proofs.RootPrefixBuilder.fbBuilderFinishSysClean_safe

/-- info: 'FlatBuffersCodeCert.Proofs.RootPrefixBuilder.fbBuilderHeadroomClean_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.Proofs.RootPrefixBuilder.fbBuilderHeadroomClean_sound

/-- info: 'FlatBuffersCodeCert.Proofs.RootPrefixBuilder.fbBuilder_aligned_spans_disjoint' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.Proofs.RootPrefixBuilder.fbBuilder_aligned_spans_disjoint

/-- info: 'FlatBuffersCodeCert.Proofs.RootPrefixBuilder.fbBuilder_reserved_align_mono' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.Proofs.RootPrefixBuilder.fbBuilder_reserved_align_mono

/-- info: 'FlatBuffersCodeCert.Proofs.Compositional.flatbuffers_all_ten_tier1_specs_hold' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.Proofs.Compositional.flatbuffers_all_ten_tier1_specs_hold

/-- info: 'FlatBuffersCodeCert.Proofs.Compositional.antiGoodhart_dual_tcb_dominance' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.Proofs.Compositional.antiGoodhart_dual_tcb_dominance

/-- info: 'FlatBuffersCodeCert.Proofs.Compositional.antiGoodhart_gaming_refuted' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.Proofs.Compositional.antiGoodhart_gaming_refuted

/-- info: 'FlatBuffersCodeCert.Proofs.Compositional.fbBatchVtableZip_sound' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.Proofs.Compositional.fbBatchVtableZip_sound

/-- info: 'FlatBuffersCodeCert.Proofs.Compositional.fbWirePrefix_and_ident_hygiene' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.Proofs.Compositional.fbWirePrefix_and_ident_hygiene

/-- info: 'FlatBuffersCodeCert.Proofs.Compositional.fbWitnessIds_pairwise_distinct' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.Proofs.Compositional.fbWitnessIds_pairwise_distinct

/-- info: 'FlatBuffersCodeCert.Proofs.Compositional.fbCampaignSlots_all_pass' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.Proofs.Compositional.fbCampaignSlots_all_pass

/-- info: 'FlatBuffersCodeCert.Spec.VectorSchema.allGoldenVectors_length' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.Spec.VectorSchema.allGoldenVectors_length

/-- info: 'FlatBuffersCodeCert.Spec.VectorSchema.allGoldenVectors_accept_count' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.Spec.VectorSchema.allGoldenVectors_accept_count

/-- info: 'FlatBuffersCodeCert.Spec.VectorSchema.allGoldenVectors_reject_count' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.Spec.VectorSchema.allGoldenVectors_reject_count

/-- info: 'FlatBuffersCodeCert.Spec.VectorSchema.allGoldenVectors_self_parity_200' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.Spec.VectorSchema.allGoldenVectors_self_parity_200

/-- info: 'FlatBuffersCodeCert.BugInjection.Historical.H1.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.BugInjection.Historical.H1.buggy_not_safe

/-- info: 'FlatBuffersCodeCert.BugInjection.Historical.H2.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.BugInjection.Historical.H2.buggy_not_safe

/-- info: 'FlatBuffersCodeCert.BugInjection.Historical.H3.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.BugInjection.Historical.H3.buggy_not_safe

/-- info: 'FlatBuffersCodeCert.BugInjection.Historical.H4.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.BugInjection.Historical.H4.buggy_not_safe

/-- info: 'FlatBuffersCodeCert.BugInjection.Historical.H5.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.BugInjection.Historical.H5.buggy_not_safe

/-- info: 'FlatBuffersCodeCert.BugInjection.Historical.H5.h5_clause2_key_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.BugInjection.Historical.H5.h5_clause2_key_not_safe

/-- info: 'FlatBuffersCodeCert.BugInjection.Historical.H6.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.BugInjection.Historical.H6.buggy_not_safe

/-- info: 'FlatBuffersCodeCert.BugInjection.Historical.H7.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.BugInjection.Historical.H7.buggy_not_safe

/-- info: 'FlatBuffersCodeCert.BugInjection.Historical.H8.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.BugInjection.Historical.H8.buggy_not_safe

/-- info: 'FlatBuffersCodeCert.BugInjection.Historical.H8.h8_clause2_double_finish_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.BugInjection.Historical.H8.h8_clause2_double_finish_not_safe

/-- info: 'FlatBuffersCodeCert.BugInjection.Mutants.M1.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.BugInjection.Mutants.M1.buggy_not_safe

/-- info: 'FlatBuffersCodeCert.BugInjection.Mutants.M2.buggy_not_safe' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.BugInjection.Mutants.M2.buggy_not_safe

/-- info: 'FlatBuffersCodeCert.BugInjection.all_ten_reversions_disproved' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms FlatBuffersCodeCert.BugInjection.all_ten_reversions_disproved
