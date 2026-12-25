import FlatBuffersCodeCert.Spec.ComplexityVectorBounds
import FlatBuffersCodeCert.BugInjection.Historical.H4.Witness

open FlatBuffersCodeCert.Spec.ComplexityVectorBounds
open FlatBuffersCodeCert.BugInjection.Historical.H4

/-- Negative control 4 (MUST FAIL): falsely claims clean `fbVerifyVectorClean` accepts 32-bit mul overflow `W4`. -/
theorem neg_04_vector_mul_overflow_accept :
    fbVerifyVectorClean h4BufLen h4MaxSize h4VecOff h4VecLen h4ElemSize = true := by
  decide
