import ZilberPink.TensorMatrix

/-!
# Weights on a tensor power with a trivial summand
-/

namespace ZilberPink.Coordinates.Tensor

variable {r m : ℕ}

/-- Sum of the differences of the two Hodge indices in a tensor.
The trivial summand in each factor has weight zero. -/
def label (w : ℤ) (a : Fin r → ℤ) (i : Slot r m) : ℤ :=
  ∑ k, (i k).elim 0 (fun j => 2 * a j - w)

end ZilberPink.Coordinates.Tensor
