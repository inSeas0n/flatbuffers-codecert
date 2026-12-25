import FlatBuffersCodeCert.BugInjection.Historical.H1.Disproof
import FlatBuffersCodeCert.BugInjection.Historical.H2.Disproof
import FlatBuffersCodeCert.BugInjection.Historical.H3.Disproof
import FlatBuffersCodeCert.BugInjection.Historical.H4.Disproof
import FlatBuffersCodeCert.BugInjection.Historical.H5.Disproof
import FlatBuffersCodeCert.BugInjection.Historical.H6.Disproof
import FlatBuffersCodeCert.BugInjection.Historical.H7.Disproof
import FlatBuffersCodeCert.BugInjection.Historical.H8.Disproof
import FlatBuffersCodeCert.BugInjection.Mutants.M1.Disproof
import FlatBuffersCodeCert.BugInjection.Mutants.M2.Disproof

namespace FlatBuffersCodeCert.BugInjection

open FlatBuffersCodeCert.Spec.SecuritySpec
open FlatBuffersCodeCert.Spec.VtableOffsetBounds
open FlatBuffersCodeCert.Spec.ComplexityVectorBounds
open FlatBuffersCodeCert.Spec.StringFlexVerifier
open FlatBuffersCodeCert.Spec.RootPrefixBuilder

/-- Master 10-slot BugInjection non-vacuity certificate: every historical reversion (`H1–H8`)
    and structural mutant (`M1–M2`) constructively refutes its corresponding Tier-1 specification. -/
theorem all_ten_reversions_disproved :
    (¬ VtableBoundsAlignSpec fbVerifyVtableReverted) ∧
    (¬ OffsetNoWrapSpec fbVerifyOffsetsReverted) ∧
    (¬ ComplexityCeilingSpec
        ComplexityState.depth ComplexityState.maxDepth
        ComplexityState.numTables ComplexityState.maxTables
        (fbComplexitySysReverted Historical.H3.h3MaxDepth Historical.H3.h3MaxTables)) ∧
    (¬ VectorMulBoundsSpec fbVerifyVectorReverted) ∧
    (¬ NulStringKeySpec fbVerifyStringReverted fbVerifyKeyReverted) ∧
    (¬ FlexVerifierSpec fbVerifyFlexReverted) ∧
    (¬ RootPrefixSpec fbVerifyRootReverted) ∧
    (¬ BuilderHeadroomSpec fbBuilderAllocReverted fbBuilderFinishSysReverted) ∧
    (¬ VtableAlignMutantSpec fbVerifyVtableAlignMutant) ∧
    (¬ FlexStringTermSpec fbFlexStringTermMutant) :=
  ⟨Historical.H1.buggy_not_safe,
   Historical.H2.buggy_not_safe,
   Historical.H3.buggy_not_safe,
   Historical.H4.buggy_not_safe,
   Historical.H5.buggy_not_safe,
   Historical.H6.buggy_not_safe,
   Historical.H7.buggy_not_safe,
   Historical.H8.buggy_not_safe,
   Mutants.M1.buggy_not_safe,
   Mutants.M2.buggy_not_safe⟩

end FlatBuffersCodeCert.BugInjection
