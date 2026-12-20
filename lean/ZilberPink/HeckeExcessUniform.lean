import ZilberPink.HeckeExcessUniformSeed
import ZilberPink.HeckeExcessFinite

/-!
# A uniform proper bound for special inputs of bounded relation degree
-/

namespace ZilberPink.Legendre.HeckeExcess

open Set Coordinates DisjointCusp TriangleCusp ModelObj Factors AffineLine MvPolynomial
noncomputable section
variable {k : ℕ}

def Invariants (z : (power k).X) := js (origin.slot line k) z

def Relation (p : PrimeChart.Pol k) (Z : Subvariety (power k).X) : Prop :=
  ∀ z ∈ (Z : Set (power k).X), eval (Invariants z) p = 0

theorem uniform_bound {Y : Subvariety (power k).X} (hy : (joint k).V.data.a Y = k)
    (M : Submodule ℂ (PrimeChart.Pol k)) [FiniteDimensional ℂ M] :
    ∃ D : Set (power k).X, IsClosed D ∧ ¬ (Y : Set (power k).X) ⊆ D ∧
      ∀ (Z : Subvariety (power k).X), Varying Z → (joint k).V.data.e Z = 0 →
        ∀ p ∈ M, p ≠ 0 → Relation p Z → (Z : Set (power k).X) ⊆ D := by
  classical
  by_cases hk : k = 0
  · subst k
    refine ⟨∅,isClosed_empty,fun h => ?_,fun Z _ _ p _ hn hp z hz => ?_⟩
    · obtain ⟨z,hz⟩ := Y.isIrreducible.1
      exact h hz
    apply hn
    refine MvPolynomial.funext fun u => ?_
    rw [Subsingleton.elim u (Invariants z),hp z hz,map_zero]
  letI : NeZero k := ⟨hk⟩
  obtain ⟨D,hD,hn,hw⟩ := outputs_bound (admissible_constrained M) hy
  refine ⟨D,hD,hn,fun Z hv he p hm hp ht => ?_⟩
  obtain ⟨x,hx,hg⟩ := exists_test_orbit p
  apply subset_of_matches hx hv he hD
  intro z hz h
  obtain ⟨G,hG,hu⟩ := hg (parameters z) (fun _ => coord_notMem _) h (ht z hz)
  have hh : Seed.out (Seed.put G) = z := by
    apply parameters_injective
    unfold parameters
    rw [Seed.out_read,Seed.read_put]
    exact funext hu
  rw [←hh]
  exact hw G ⟨p,hm,hp,hG⟩

theorem finite_special_cover (k d : ℕ) :
    ∃ H : Set (Subvariety (power k).X), H.Finite ∧
      (∀ T ∈ H, T < whole (power k).X ∧ Varying T ∧ T ∈ (joint k).V.data.special) ∧
      ∀ Z ∈ (joint k).V.data.special, Varying Z → ∀ p : PrimeChart.Pol k, p ≠ 0 → p.totalDegree ≤ d →
        Relation p Z → ∃ T ∈ H, Z ≤ T := by
  obtain ⟨D,hD,hn,hd⟩ := uniform_bound (standard_power_domain origin k) (restrictTotalDegree (Fin k) ℂ d)
  let H := {Z ∈ inside D | Varying Z ∧ (joint k).V.data.e Z = 0}
  refine ⟨maximalMembers H,finite_maximal_varying hD,fun T h => ?_,fun Z hz hv p hp hg ht => ?_⟩
  · exact ⟨lt_of_le_of_ne (le_whole T) (fun he => hn (he ▸ h.1.1)),h.1.2.1,(special_iff _).mpr h.1.2.2⟩
  have he := (special_iff _).mp hz
  have hm : Z ∈ H := ⟨hd _ hv he p ((mem_restrictTotalDegree _ _ _).mpr hg) hp ht,hv,he⟩
  have hi := sdim_strictMono (power k).smooth.1
  exact exists_maximal_above sdim H (sdim (whole (power k).X))
    (fun Z _ => hi.monotone (le_whole Z)) (fun _ _ _ _ h => hi h) hm

end
end ZilberPink.Legendre.HeckeExcess
