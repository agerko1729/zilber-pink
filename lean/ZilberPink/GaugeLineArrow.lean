import ZilberPink.GaugeLineData

/-!
# Composition and the identity in an adapted frame
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

variable {P : Finset ℂ} {r : ℕ} {a : Fin r → ℤ} {A B C : Data r} {F G : ℂ → Mat r}

theorem upper_mul {X Y : Mat r} (h : upper a X) (k : upper a Y) : upper a (X*Y) := by
  intro i j hij
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro l _
  rcases lt_or_ge (a i) (a l) with hl | hl
  · rw [h _ _ hl,zero_mul]
  rw [k _ _ (hl.trans_lt hij),mul_zero]

theorem Arrow.comp (h : Arrow P a B C G) (k : Arrow P a A B F) : Arrow P a A C (fun z => G z * F z) := by
  refine ⟨h.regular.product k.regular,h.horizontal.comp k.horizontal,
    fun z hz => upper_mul (h.filtered z hz) (k.filtered z hz),fun z hz u v => ?_⟩
  simp only [← Matrix.mulVec_mulVec,k.preserves z hz,h.preserves z hz]

theorem Arrow.identity (h : ∀ i z, z ∉ P → A i z = B i z) : Arrow P a A B (fun _ => 1) := by
  refine ⟨Regular.constant _ _,fun z hz => ?_,fun _ _ i j hij => ?_,fun z hz u v => ?_⟩
  · simp only [one_mul,mul_one,h none z hz,sub_self]
    exact hasDerivAt_const _ _
  · have he : i ≠ j := fun hh => hij.ne (congrArg a hh)
    simp [he]
  simp only [Matrix.one_mulVec,bracket,h _ z hz]

end FilteredLine
end
end ZilberPink.Fuchsian
