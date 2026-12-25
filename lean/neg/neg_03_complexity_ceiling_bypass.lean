import FlatBuffersCodeCert.Spec.ComplexityVectorBounds

open FlatBuffersCodeCert.Spec.ComplexityVectorBounds

/-- Negative control 3 (MUST FAIL): falsely claims clean `fbCheckComplexityClean` accepts `numTables = maxTables`. -/
theorem neg_03_complexity_ceiling_bypass :
    fbCheckComplexityClean 0 2 64 2 = true := by
  decide
