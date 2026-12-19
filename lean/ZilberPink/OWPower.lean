import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Complex.Basic

/-!
# Tensor powers in word coordinates
-/

namespace ZilberPink.OrbitDescent

variable {ι R : Type*}

def power (α : Type*) [Fintype α] [CommMonoid R] (A : Matrix ι ι R) :
    Matrix (α → ι) (α → ι) R :=
  fun i j => ∏ k : α, A (i k) (j k)

def perm {α : Type*} (s : Equiv.Perm α) (u : (α → ι) → R) : (α → ι) → R :=
  fun k => u (k ∘ s)

end ZilberPink.OrbitDescent
