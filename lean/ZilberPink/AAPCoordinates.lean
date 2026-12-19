import ZilberPink.AAETangent
import ZilberPink.AAEVelocity

/-!
# A dominant coordinate projection of an implicit germ
-/

namespace ZilberPink.Precision.Locus

open Filter Coordinates Separation PrimeChart MvPolynomial
open scoped Topology
noncomputable section

variable {n : ℕ} {s : Finset (Fin n)} {p : PolyField n} {x : Vec n} (C : Chart s p x)

theorem Chart.exists_free_projection :
    ∃ j : Fin (dimension s) ↪ Fin n, (PrimeSpectrum.comap (rename j).toRingHom C.prime).asIdeal = ⊥ := by
  classical
  let H := fderiv ℂ C.c 0
  let A := LinearMap.toMatrix' H.toLinearMap
  have hi : LinearIndependent ℂ A.col := by
    apply Matrix.mulVec_injective_iff.mp
    intro u v he
    apply C.immersed
    simpa only [A,LinearMap.toMatrix'_mulVec] using he
  obtain ⟨i,hd,_⟩ := exists_bounded_columns A hi
  let P := selectMap i
  have he (v) : (A.submatrix i id).mulVec v = P (H v) := by
    change P (A.mulVec v) = _
    rw [show A = LinearMap.toMatrix' H.toLinearMap from rfl,LinearMap.toMatrix'_mulVec]
    rfl
  have hs : Function.Surjective (P.comp H) := by
    intro u
    obtain ⟨v,hv⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr
      ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)) u
    exact ⟨v,(he v).symm.trans hv⟩
  have hj : Function.Injective i := by
    intro a b hab
    by_contra hn
    obtain ⟨v,hv⟩ := hs (Pi.single a 1)
    have h : (P.comp H) v a = (P.comp H) v b := congrArg (H v) hab
    simp [hv,Ne.symm hn] at h
  refine ⟨⟨i,hj⟩,bot_unique fun q hq => ?_⟩
  change ∀ᶠ v in 𝓝 0, eval (C.c v) (rename i q) = 0 at hq
  have hD : HasStrictFDerivAt (P ∘ C.c) (P.comp H) 0 :=
    P.hasStrictFDerivAt.comp 0 C.analytic.hasStrictFDerivAt
  have hh : ∀ᶠ y in 𝓝 ((P ∘ C.c) 0), eval y q = 0 := by
    rw [← hD.map_nhds_eq_of_surj (LinearMap.range_eq_top.mpr hs), eventually_map]
    exact hq.mono fun v h => (eval_rename i (C.c v) q).symm.trans h
  change q = 0
  by_contra h
  obtain ⟨_,hn,hz⟩ := ((frequently_eval_ne h _).and_eventually hh).exists
  exact hn hz

theorem Chart.finrank_zariskiTangent (hz : ∀ j ∈ s, eval x (p j) = 0) :
    Module.finrank ℂ (zariskiTangent C.prime x) = dimension s := by
  rw [C.zariskiTangent_eq hz,LinearMap.finrank_range_of_inj C.immersed]
  simp

end
end ZilberPink.Precision.Locus
