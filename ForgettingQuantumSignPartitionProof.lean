module

public import Mathlib.Analysis.SpecialFunctions.Exp

@[expose] public section
namespace ForgettingQuantum
namespace OppositeGibbsProof

/-- In paper notation this is cosh y + z sinh y. -/
noncomputable def signPartition (z y : ℝ) : ℝ :=
  ((1+z)*Real.exp y+(1-z)*Real.exp (-y))/2

end OppositeGibbsProof
end ForgettingQuantum

#print axioms ForgettingQuantum.OppositeGibbsProof.signPartition
