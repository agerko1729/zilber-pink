import ZilberPink.CharacterSlideGroup
import ZilberPink.CharacterSlideComparison
import ZilberPink.PunctureRigidityCharacters
import ZilberPink.MotionSpectrumFixed

/-! Cardinality, rigidity and arithmeticity tests for moving characters in arbitrary ordinary markings. -/

namespace ZilberPink.CharacterSlide

open Set Function Matrix Coordinates Module
noncomputable section

open Fuchsian PlaneVariation Infinitesimal AffineLine PathCover LogDegree
open Filter ScottMotion Energy.Characters MeridianOrbit
open scoped Topology Matrix.Norms.Frobenius

variable {l r : ℕ}

open Equations.Filtered Arithmetic Trace RiemannCover.Inertia

variable {P : Finset ℂ} {x : punctured P} {V : Variation (model P) r}
  {A : ℂ → Mat r} {d : Fin r → ℤ} (C : Realization V A) (hn : NormalSplit P A d)

theorem criteria (hc : CountableTraces V x) {S : Set (FundamentalGroup (punctured P) x)}
    (hg : Submonoid.closure S = ⊤) (hs : S.Finite) :
    ScalarOrbit.Criteria (ScalarOrbit.ordinary (slides x).subtype (character V x)) S r
      (AdjointMotion.characters C hn x).Finite (AdjointMotion.characters C hn x).ncard := by
  rw [characters_eq C hn hc,orbit_cast]
  obtain ⟨hf,hn'⟩ := ScalarOrbit.map_orbit (slides x).subtype (Int.castRingHom ℂ) Int.cast_injective (character V x)
  rw [hf,hn']
  exact ScalarOrbit.integer_criteria _ _ (integralRep V x) (fun _ => rfl) hg hs

theorem character_bound (h : (AdjointMotion.characters C hn x).Finite)
    {S : Set (FundamentalGroup (punctured P) x)} (hg : Submonoid.closure S = ⊤) (hs : S.Finite) :
    (AdjointMotion.characters C hn x).ncard ≤ ScalarOrbit.bound S r :=
  (criteria C hn ((finite_characters_iff C hn x).mp h).1 hg hs).size h

theorem characters_of_physical {n : ℕ} (b : MeridianCircuit x n) (hr : PhysicallyRigid b V) :
    AdjointMotion.characters C hn x = {fun g => (V.loopMatrices (classicalLine P) x g).trace} := by
  have ht : AdjointMotion.characters C hn x ⊆ {fun g => (V.loopMatrices (classicalLine P) x g).trace} := by
    rintro _ ⟨a,rfl⟩
    obtain ⟨T,hT,hg⟩ := hr (moved C hn a.σ a.e) (paired C hn a.σ b a.e a.slide a.sites)
    exact funext fun g => Scott.trace_eq_of_similar ((isUnit_iff_isUnit_det T).mpr (isUnit_iff_ne_zero.mpr hT)) (hg g)
  have h := (finite_singleton _).subset ht
  have hc := ((finite_characters_iff C hn x).mp h).1
  refine subset_antisymm ht (singleton_subset_iff.mpr ?_)
  rw [characters_eq C hn hc]
  exact ⟨Change.refl _,slide_refl _,fun _ _ => rfl,fun _ => by rw [Change.loops_refl]; rfl⟩

theorem arithmetic_iff_matches (hp : ∀ z ∈ P, IsAlgebraic ℚ z) (x : punctured P) :
    ArithmeticConnection V ↔ Matches C hn x :=
  (arithmetic_iff_omissions hp (defaultMark_algebraic P)).trans
    ((omitsDisks_iff_at (defaultMark P) x).trans (omitsDisks_iff_matches C hn x))

theorem finite_iff_arithmetic (hp : ∀ z ∈ P, IsAlgebraic ℚ z) (x : punctured P) :
    (AdjointMotion.characters C hn x).Finite ↔ ArithmeticConnection V ∧ Cyclic V x := by
  rw [all_characters_iff_cyclic,countable_iff_matches C hn x,arithmetic_iff_matches C hn hp x]

end
end ZilberPink.CharacterSlide
