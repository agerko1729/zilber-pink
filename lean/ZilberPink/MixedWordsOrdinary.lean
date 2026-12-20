import ZilberPink.MixedWordsAction
import ZilberPink.MixedWordsIdeals
import ZilberPink.FrickeBlockArithmetic
import ZilberPink.GroupRigidityFixed

/-!
# The ordinary rank-six test for the arithmetic connection
-/

namespace ZilberPink.Fuchsian.MixedWords

open Matrix Coordinates AffineLine PathCover ConjugateReturn FrickeBlock
open Infinitesimal RiemannCover.Inertia PlaneVariation Set
open scoped Matrix.Norms.Frobenius
noncomputable section

local notation "P" => Fricke.points

structure Generators (x : punctured P) where
  a : FundamentalGroup (punctured P) x
  b : FundamentalGroup (punctured P) x
  one : Meridian (some 1) a
  zero : Meridian (some 0) b
  both : Meridian none (a*b)
  generates : Subgroup.closure ({a,b} : Set (FundamentalGroup (punctured P) x)) = ⊤

theorem exists_generators (x : punctured P) : Nonempty (Generators x) := by
  obtain ⟨a,b,ha,hb,hab,h⟩ := Fricke.generators x
  exact ⟨⟨a,b,ha,hb,hab,h⟩⟩

def Generators.word {x : punctured P} (L : Generators x) := circuit L.a L.b

variable {r : ℕ} {V : Variation (model P) r} {z : Space P}
  (D : V.MonodromySplit (smooth P) z) {x : punctured P}
  (L : Generators x) {A : ℂ → Mat D.s} (C : Realization D.moving.variation A) (ha : LogarithmicEnds P A)

theorem arithmetic_iff (hx : IsAlgebraic ℚ x.val) (hr : D.s = 6) :
    ArithmeticConnection V ↔ ∀ σ, Known (conjugateRep x C σ algebraic_zero_one ha) L.word := by
  let W := D.moving.variation
  let ρ := fun σ => conjugateRep x C σ algebraic_zero_one ha
  obtain ⟨S,_,hs⟩ := exists_generating_loops P x
  rw [ArithmeticConnection.iff_moving D algebraic_zero_one]
  constructor
  · intro h σ
    have ht (g : FundamentalGroup (punctured P) x) : IsAlgebraic ℚ (ρ σ g).trace := by
      obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
      change FundamentalGroup.fromPath (.mk γ) = g at hγ
      subst g
      unfold ρ
      rw [conjugateRep,returnRep_trace,returnRep_loop,trace_of_arithmetic algebraic_zero_one C ha hs h]
      exact FrickeSpin.ordinary_algebraic _ _
    exact ⟨ht _,ht _⟩
  intro h
  obtain ⟨F⟩ := bracket_frames D hr
  apply (iff_algebraic_short algebraic_zero_one C ha hs hx).mpr
  intro γ _ σ
  have hρ (g) : ρ σ g ∈ D.E.bracketGroup :=
    GroupRigidity.monodromy_preserves_bracket D (of x.val x.property)
      (conjugateRep_mem x C σ algebraic_zero_one ha hx g)
  have hm (q : Pole P) {u : FundamentalGroup (punctured P) x} (hu : Meridian (Physical.place q) u) :
      Spectral (ρ σ u) := fun _ ht => algebraic_spectrum x C σ algebraic_zero_one ha hx hu ht
  have hh := (F.action (ρ σ) hρ).algebraic L.generates
    (hm (some ⟨1,by simp [Fricke.points]⟩) L.one)
    (hm (some ⟨0,by simp [Fricke.points]⟩) L.zero) (hm none L.both) (h σ)
    (FundamentalGroup.fromPath (.mk γ))
  unfold ρ at hh
  rw [conjugateRep,returnRep_trace,returnRep_loop] at hh
  exact hh

end
end ZilberPink.Fuchsian.MixedWords
