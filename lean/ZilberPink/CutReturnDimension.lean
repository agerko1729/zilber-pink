import ZilberPink.RealSamplingMap

/-!
# Holding all but one polynomial coordinate constant
-/

namespace ZilberPink.Precision.Locus

open Set Function Filter Metric Coordinates MvPolynomial PrimeChart Separation Module RealSampling
open scoped Topology
noncomputable section

variable {n : ℕ}

variable {s : Finset (Fin n)} {q : PolyField n} {w : Vec n} (A : Chart s q w)
    {p : PolyField n} {i : Fin n} {c : Vec n}

theorem Chart.dimension_of_cut (hz : ∀ k ∈ s, eval w (q k) = 0) (hd : (atPoint p w).det ≠ 0)
    (hp : ∀ j ≠ i, p j - C (c j) ∈ A.prime.asIdeal) : dimension s ≤ 1 := by
  let D := (atPoint p w).mulVecLin.comp (fderiv ℂ A.c 0).toLinearMap
  have hi : Injective D :=
    (Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))).comp A.immersed
  have he (v) (j) (hj : j ≠ i) : D v j = 0 := by
    have ht := (A.tangent_iff hz _).mp ((A.tangent _).mp ⟨v,rfl⟩) _ (hp j hj)
    simp only [map_sub,eval_C,fderiv_sub_const] at ht
    exact (differential _ _ _).symm.trans ht
  let F := (LinearMap.proj i).comp D
  have hf : Injective F := by
    intro v u h
    apply hi
    funext j
    by_cases hj : j = i
    · subst j
      exact h
    rw [he v j hj,he u j hj]
  simpa only [Vec,finrank_pi,Fintype.card_fin,finrank_self] using LinearMap.finrank_le_finrank_of_injective hf

end
end ZilberPink.Precision.Locus
