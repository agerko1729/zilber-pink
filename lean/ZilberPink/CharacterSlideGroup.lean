import ZilberPink.CharacterSlideCyclic
import ZilberPink.CharacterSlideOrbit

/-! The group of ordinary pure-slide automorphisms and its integral character. -/

namespace ZilberPink.CharacterSlide

open Set Function Matrix Coordinates Module
noncomputable section

open Fuchsian PlaneVariation Infinitesimal AffineLine PathCover LogDegree
open Filter ScottMotion Energy.Characters MeridianOrbit
open scoped Topology Matrix.Norms.Frobenius

variable {l r : ℕ}

open Arithmetic Trace ClosedFamily

variable {P : Finset ℂ} (V : Variation (model P) r) (x : punctured P)

def slides : Subgroup (MulAut (FundamentalGroup (punctured P) x)) where
  carrier := {f | ∃ e : Change ⟨P,x⟩ ⟨P,x⟩, Slide e ∧ (∀ t ∈ P, e.map t = t) ∧ e.loops = f}
  one_mem' := ⟨_,slide_refl _,fun _ _ => rfl,Change.loops_refl _⟩
  mul_mem' := by
    rintro a b ⟨e,he,hi,rfl⟩ ⟨f,hf,hj,rfl⟩
    exact ⟨f.trans e,hf.trans he,fun t ht => (congrArg e.map (hj t ht)).trans (hi t ht),f.loops_trans e⟩
  inv_mem' := by
    rintro a ⟨e,he,hi,rfl⟩
    exact ⟨e.symm,he.symm,fun t ht => e.map.symm_apply_eq.mpr (hi t ht).symm,e.loops_symm⟩

def integralRep : FundamentalGroup (punctured P) x →* Matrix (Fin r) (Fin r) ℤ :=
  (V.integerPiMatrices (mark x)).comp (onClassical x)

def character (g : FundamentalGroup (punctured P) x) : ℤ := (integralRep V x g).trace

theorem character_cast (g : FundamentalGroup (punctured P) x) :
    (character V x g : ℂ) = (V.loopMatrices (classicalLine P) x g).trace := by
  change (Int.castRingHom ℂ) (V.integerPiMatrices (mark x) (onClassical x g)).trace = _
  rw [AddMonoidHom.map_trace,V.integerPiMatrices_cast]
  rfl

theorem orbit_cast :
    orbit V x = traceOrbit (slides x).subtype ((Int.castRingHom ℂ) ∘ character V x) := by
  ext χ
  constructor
  · rintro ⟨e,he,ht,hg⟩
    exact ⟨⟨e.loops,e,he,ht,rfl⟩,funext fun g => (character_cast V x _).trans (hg g).symm⟩
  rintro ⟨⟨_,e,he,ht,rfl⟩,rfl⟩
  exact ⟨e,he,ht,fun _ => character_cast V x _⟩

theorem finite_orbit_iff : (orbit V x).Finite ↔ (traceOrbit (slides x).subtype (character V x)).Finite := by
  rw [orbit_cast]
  exact (ScalarOrbit.map_orbit (slides x).subtype (Int.castRingHom ℂ) Int.cast_injective (character V x)).1

def Cyclic (V : Variation (model P) r) (x : punctured P) : Prop :=
  ∀ (e : Change ⟨P,x⟩ ⟨P,x⟩), Slide e → (∀ t ∈ P, e.map t = t) → ∀ g,
    (range fun k : ℕ => (V.loopMatrices (classicalLine P) x ((e.loops^k) g)).trace).Finite

theorem finite_iff_cyclic : (orbit V x).Finite ↔ Cyclic V x := by
  constructor
  · intro h e he ht g
    refine (h.image (fun χ => χ g)).subset ?_
    rintro _ ⟨k,rfl⟩
    obtain ⟨f,hf,hu,hm⟩ := (slides x).pow_mem (show e.loops ∈ slides x from ⟨e,he,ht,rfl⟩) k
    dsimp only
    rw [←hm]
    exact ⟨_,⟨f,hf,hu,fun _ => rfl⟩,rfl⟩
  intro h
  rw [finite_orbit_iff]
  obtain ⟨S,hs,hg⟩ := AffineLine.finite_alphabet P x
  apply (ScalarOrbit.finite_iff_cyclic (slides x).subtype (character V x) (integralRep V x) (fun _ => rfl) hg hs).mpr
  rintro ⟨_,e,he,ht,rfl⟩ g _
  apply Set.Finite.of_injOn (f:=Int.castRingHom ℂ) _ Int.cast_injective.injOn (h e he ht g)
  rintro _ ⟨k,rfl⟩
  exact ⟨k,(character_cast V x _).symm⟩

theorem all_characters_iff_cyclic {A : ℂ → Mat r} {d : Fin r → ℤ} (C : Realization V A) (hn : NormalSplit P A d) :
    (AdjointMotion.characters C hn x).Finite ↔ Equations.Filtered.CountableTraces V x ∧ Cyclic V x := by
  rw [finite_characters_iff C hn x,finite_iff_cyclic]

end
end ZilberPink.CharacterSlide
