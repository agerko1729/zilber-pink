import ZilberPink.HodgeBasisSemantics
import ZilberPink.LocalTensors

/-!
# Integral spanning families measured by the polarization
-/

namespace ZilberPink.Coordinates.Tensor

open Set
noncomputable section

variable {r m k : ℕ} {Q P : Matrix (Fin r) (Fin r) ℚ} {S : Set (Word r m k → ℂ)}

/-- Integral Hodge sets will supply the basis vectors. The bound is
on squared length for the induced tensor polarization. -/
def PairBound (Q : Matrix (Fin r) (Fin r) ℚ) (S : Set (Word r m k → ℂ)) (H : ℕ) : Prop :=
  ∃ n, ∃ b : Fin n → Word r m k → ℂ,
    LinearIndependent ℂ b ∧ (∀ j, b j ∈ S) ∧ (∀ j, (pair m k Q (b j) (b j)).re ≤ (H : ℝ)^2) ∧
      S ⊆ Submodule.span ℂ (range b)

theorem PairBound.mono {H K : ℕ} (h : PairBound Q S H) (hH : H ≤ K) : PairBound Q S K := by
  obtain ⟨n,b,hi,hb,he,hS⟩ := h
  refine ⟨n,b,hi,hb,fun j => (he j).trans ?_,hS⟩
  gcongr

theorem PairBound.image {H : ℕ} (h : PairBound Q S H) (e : RationalChange r)
    (hp : ∀ v u, pairing P (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u) :
    PairBound P ((rho m k e.l).mulVec '' S) H := by
  obtain ⟨n,b,hi,hb,he,hS⟩ := h
  let L := (rho m k e.l).mulVecLin
  have hL : Function.Injective L := by
    intro v u h
    change (rho m k e.l).mulVec v = (rho m k e.l).mulVec u at h
    simpa only [Matrix.mulVec_mulVec,← rho_mul,e.vl,rho_one,Matrix.one_mulVec] using
      congrArg (rho m k e.v).mulVec h
  refine ⟨n,L ∘ b,hi.map' L (LinearMap.ker_eq_bot.mpr hL),fun j => ⟨_,hb j,rfl⟩,?_,?_⟩
  · intro j
    change (pair m k P ((rho m k e.l).mulVec (b j)) ((rho m k e.l).mulVec (b j))).re ≤ _
    rw [pair_isometry m k hp]
    exact he j
  rintro _ ⟨v,hv,rfl⟩
  rw [range_comp,← Submodule.map_span]
  exact ⟨v,hS hv,rfl⟩

theorem pair_upper_bound (Q : Matrix (Fin r) (Fin r) ℚ) (m k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ v, (pair m k Q v v).re ≤ ((C : ℝ) * ‖v‖)^2 := by
  let L := (rho m k (Q.map (algebraMap ℚ ℂ))).mulVecLin.toContinuousLinearMap
  obtain ⟨C,hC⟩ := exists_nat_ge (max 1 ((Fintype.card (Word r m k) : ℝ) * ‖L‖))
  have h₁ : 1 ≤ (C : ℝ) := (le_max_left _ _).trans hC
  have h₂ : (Fintype.card (Word r m k) : ℝ) * ‖L‖ ≤ (C : ℝ)^2 :=
    ((le_max_right _ _).trans hC).trans (by nlinarith only [h₁])
  refine ⟨C,by exact_mod_cast h₁,fun v => ?_⟩
  calc
    _ ≤ ‖pair m k Q v v‖ := Complex.re_le_norm _
    _ ≤ ∑ i, ‖v i * L v i‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Word r m k, ‖v‖ * (‖L‖ * ‖v‖) := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_mul]
      exact mul_le_mul (norm_le_pi_norm v i) ((norm_le_pi_norm _ _).trans (L.le_opNorm v))
        (norm_nonneg _) (norm_nonneg _)
    _ = ((Fintype.card (Word r m k) : ℝ) * ‖L‖) * ‖v‖^2 := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      ring
    _ ≤ ((C : ℝ) * ‖v‖)^2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right h₂ (sq_nonneg _)

theorem pairBound_of_basisBound (Q : Matrix (Fin r) (Fin r) ℚ) (m k : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ (S : Set (Word r m k → ℂ)) (H : ℕ), BasisBound S H → PairBound Q S (C * H) := by
  obtain ⟨C,hC,h⟩ := pair_upper_bound Q m k
  refine ⟨C,hC,fun S H hB => ?_⟩
  obtain ⟨n,b,hi,hb,he,hS⟩ := hB
  refine ⟨n,b,hi,hb,fun j => (h _).trans ?_,hS⟩
  rw [Nat.cast_mul]
  gcongr
  exact (pi_norm_le_iff_of_nonneg (Nat.cast_nonneg _)).mpr (he j)

end
end ZilberPink.Coordinates.Tensor
