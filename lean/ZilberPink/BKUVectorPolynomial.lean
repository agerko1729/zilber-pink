import ZilberPink.ACCEquations
import ZilberPink.ACCGenerated

/-!
# Finite precision for integer equations on a dyadic orbit

The bound uses the index of the orbit row lattice and the
size of an integral frame for its saturation.
-/

namespace ZilberPink.DyadicOrbit.MatrixRows

open ShortRows MvPolynomial
noncomputable section
local notation "R" => ℤ_[2]

variable {Γ : Type} [Group Γ] {r d H L q : ℕ} {τ : Γ →* Matrix (Fin r) (Fin r) R}

private theorem divisible_row {A : Action Γ (Space q)} {v : Space q}
    (h : ∀ g, (2:R)^L ∣ A.row g v) {f : Module.Dual R (Space q)} (hf : f ∈ A.rows) :
    (2:R)^L ∣ f v := by
  change f ∈ Submodule.span R (Set.range A.row) at hf
  induction hf using Submodule.span_induction with
  | mem f hf => obtain ⟨g,rfl⟩ := hf; exact h g
  | zero => exact dvd_zero _
  | add f g _ _ hf hg => exact dvd_add hf hg
  | smul b f _ hf => exact dvd_mul_of_dvd_right hf b

private theorem divisible_test {A : Action Γ (Space q)} {v : ZVec q}
    (h : ∀ g, (2:R)^L ∣ A.row g (column v)) {f : ZVec q} (hf : test f ∈ saturation A.rows) :
    2^L ∣ A.saturatedIndex * (dotProduct f v).natAbs := by
  have he : A.saturatedIndex • test f ∈ A.rows :=
    A.rows.toAddSubgroup.nsmul_relIndex_mem (K := (saturation A.rows).toAddSubgroup) hf
  have hd := divisible_row h he
  have hm : (2:R)^L ∣ (((A.saturatedIndex:ℤ) * dotProduct f v:ℤ):R) := by
    simpa only [LinearMap.smul_apply,nsmul_eq_mul,test_column,Int.cast_mul,Int.cast_natCast] using hd
  have hi := (PadicInt.pow_p_dvd_int_iff _ _).mp hm
  simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hi

theorem BoundedIndexAndBasis.equation_of_mod (hb : BoundedIndexAndBasis τ d H)
    {v : ZVec (Poly.width r d)} (hv : H*H*height v < 2^L)
    (h : ∀ g, (2:R)^L ∣ eval₂ (Int.castRingHom R) (coordinates (τ g)) (Poly.decode ℤ r d v).val) :
    Poly.decode ℤ r d v ∈ equations τ d := by
  obtain ⟨hi,hb,F,hF,J,hJ⟩ := hb
  rw [index_coefficients] at hi hb
  have hd (g) : (2:R)^L ∣ (coefficientAction τ d).row g (column v) := by
    rw [← (presentation τ d).rows, row_eq,project_eval]
    exact h g
  apply (mem_equations hJ v).mpr
  intro i hni
  have hf : test (F.cov i) ∈ saturation (coefficientAction τ d).rows := by
    rw [← hJ.2.2]
    exact Submodule.subset_span ⟨⟨i,hni⟩,rfl⟩
  have hm := divisible_test hd hf
  by_contra bad
  have hlo := Nat.le_of_dvd (Nat.mul_pos hi (Int.natAbs_pos.mpr bad)) hm
  have hh : (dotProduct (F.cov i) v).natAbs ≤ H * height v :=
    (dot_le _ _).trans (Nat.mul_le_mul_right _ ((F.cov_bound i).trans hF))
  rw [mul_assoc] at hv
  exact (not_le_of_gt hv) (hlo.trans (Nat.mul_le_mul hb hh))

end
end ZilberPink.DyadicOrbit.MatrixRows
