import ZilberPink.TransvectionDilation
import ZilberPink.TransvectionLocus
import ZilberPink.LegendrePair

/-!
# Arithmetic extension and the exceptional-point test for two elliptic families
-/

namespace ZilberPink.Legendre

open Set Coordinates AffineLine
noncomputable section

theorem algebraic_triple : ∀ t ∈ triple, IsAlgebraic ℚ t := by
  intro t ht
  simp only [triple,Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with rfl | rfl | rfl
  · exact isAlgebraic_zero
  · exact isAlgebraic_one
  rw [← one_add_one_eq_two]
  exact isAlgebraic_one.add isAlgebraic_one

theorem pair_adjoint {x : Space triple} (hx : IsAlgebraic ℚ (planePoint x).val)
    (D : pair.MonodromySplit (smooth triple) x) : HasAdjoint algebraic_triple hx D :=
  (show first.Affine from Parameter.shifted_affine _ _ _).hasAdjoint_pair _ hx
    (show second.Affine from Parameter.shifted_affine _ _ _) D

theorem pair_finite_iff {z : Space triple} {Γ : Subgroup (RationalChange 4)}
    (hΓ : pair.monodromyGroup z ≤ Γ) (hl : pair.DomainLevel (smooth triple) z Γ) :
    FiniteUnion (pair.atypicalByDimension hΓ) ↔ (Parameter.simultaneous first second).Finite :=
  first.finite_pair_iff second (pair_ranks z).2.2 (pair_ranks z).2.1 hΓ hl

namespace Dilation

variable {c : ℂ} (h : c ≠ 0) (hp : c ≠ 1) (hm : c ≠ -1)
include hp hm

theorem center_numerical : point (center h) ∈ (system h).data.numerical := by
  rw [(system h).point_numerical_iff_curve (sdim_whole _).le (analyticCover _ (whole _)),
    center_rank, (independent_ranks h hp hm (center h)).2.2]
  norm_num

theorem not_spread : ¬ (system h).OrbitSpreadLE univ 1 := by
  intro hh
  have hi := ((system h).orbitSpreadLE_iff (whole _)).mp hh (center h) (mem_univ _)
  rw [(independent_ranks h hp hm (center h)).2.2,center_rank] at hi
  omega

theorem moving_orbits {z : Space (poles c)} (D : (system h).MonodromySplit (smooth (poles c)) z) :
    D.moving.variation.data.a = (system h).data.a := by
  obtain ⟨hu,hv⟩ := independent_loops h hp hm z
  have hg := (left c).variation.independent_unipotent_derived (right h).variation rfl (smooth _) hu hv z
  have hh : EndHodge.subspace (derivedSpan ((system h).genericGroup z)) ≤ D.E.space := by
    rw [D.monodromy]
    exact (congrArg EndHodge.subspace hg).le
  exact funext ((system h).orbit_of_contains_derived (smooth _) z D.moving hh)

variable {z : Space (poles c)} {Γ : Subgroup (RationalChange 4)}
    (hΓ : (system h).monodromyGroup z ≤ Γ)
    (hl : (system h).DomainLevel (smooth _) z Γ)
include hl

theorem center_atypical : point (center h) ∈ (system h).atypicalByDimension hΓ := by
  let V := system h
  rw [V.atypicalByDimension_eq (smooth _) hΓ hl,Variation.chosenCombined,V.chosenImageNumerical_eq,
    V.imageNumerical_eq_smooth (smooth _)]
  exact Or.inl (center_numerical h hp hm)

theorem finite_iff_simultaneous :
    FiniteUnion ((system h).atypicalByDimension hΓ) ↔ (Parameter.simultaneous (left c) (right h)).Finite :=
  (left c).finite_pair_iff (right h) (independent_ranks h hp hm z).2.2 (independent_ranks h hp hm z).2.1 hΓ hl

end Dilation
end
end ZilberPink.Legendre
