module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Matrix.Mul

@[expose] public section
open Matrix

namespace ForgettingQuantum
namespace ChoiBasisProof

def frameUnit {N : Type*} (U : Matrix N N ℂ) (i j : N) : Matrix N N ℂ :=
  vecMulVec (fun a => U a i) (fun b => star (U b j))

end ChoiBasisProof
end ForgettingQuantum

#print axioms ForgettingQuantum.ChoiBasisProof.frameUnit
