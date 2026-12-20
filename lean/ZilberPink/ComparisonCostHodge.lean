import ZilberPink.CMHeightJoint

/-!
# Short integral bases in a common marking

The power can depend on the tensor format. The isometry at a given
point is the same for every tensor format.
-/

namespace ZilberPink.Legendre.CM

open Coordinates Tensor
noncomputable section

theorem gradeCost_short_bases (r m k t : ℕ) :
    ∃ N : ℕ, ∀ {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
      {B : Mat r} {b : ℕ}, Polarized w a Q B → 2 ≤ b → GradeCost (grade w a B) (b^t) →
        HodgeBasisBound w a B m k (b^N) := by
  obtain ⟨C,d,hC,h⟩ := uniform_basisHeight_of_grade_span r m k
  obtain ⟨N,hN⟩ := absorb_constant C ((t*2+1)*d)
  refine ⟨N,?_⟩
  intro w a Q B b hB hb hg
  obtain ⟨I,T,hs,hT⟩ := hg.generators hB
  have hh : 1+(b^t)^2 ≤ b^(t*2+1) := absorb_one hb (pow_mul b t 2).symm.le
  have hm : 1+(↑(b^t):ℝ)^2 ≤ (b:ℝ)^(t*2+1) := by exact_mod_cast hh
  have he : basisHeight w a B m k ≤ b^N := by
    apply hN hb
    rw [pow_mul]
    exact (h hB T hs _ (sq_nonneg _) hT).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm _) hC.le)
  have hv := basisHeight_spec w a B m k
  exact ⟨hv.1.trans he,fun j hj p => (hv.2 j hj p).mono he⟩

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {S : Set X}

theorem HasGradeBound.short_bases (h : HasGradeBound V S) :
    ∃ (Q : Matrix (Fin r) (Fin r) ℚ) (N : ℕ → ℕ → ℕ), ∀ x ∈ S,
      Chow.DefinedOverAlgebraics M.chow {x} → ∃ e : RationalChange r, e.integral ∧
        (∀ u v, pairing Q (e.l.mulVec u) (e.l.mulVec v) = pairing (V.Q x) u v) ∧
        Polarized V.weight V.label Q (e.l * V.H x x) ∧
        ∀ m k, HodgeBasisBound V.weight V.label (e.l * V.H x x) m k (pointBudget M x ^ N m k) := by
  obtain ⟨Q,t,h⟩ := h
  choose N hN using fun m k => gradeCost_short_bases r m k t
  refine ⟨Q,N,fun x hx he => ?_⟩
  obtain ⟨e,hi,hQ,hB,hg⟩ := h x hx he
  exact ⟨e,hi,hQ,hB,fun m k => hN m k hB (two_le_pointBudget M x) hg⟩

end
end ZilberPink.Legendre.CM
