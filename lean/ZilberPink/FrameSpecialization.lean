import ZilberPink.FreeMarkingReturns

/-!
# Approximating a presentation while restoring a frame
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}

open FrameTuple FreeCoordinates
variable {h n q : ℕ} {p : Vec (h+r*r)} {C : Specialization.Chart p n}
    {w : Vec h → Space d l} {v : Vec h → Fin l → ℂ} {x : punctured P}

variable {k : ℕ} {a : Vec n} {b : Vec k} {D : Vec k → Mat r}

def reframe (π : Fin (h+r*r) → Fin k) (D : Vec k → Mat r) (z : Vec k) :=
  pack (base h r (z ∘ π)) (D z)

theorem continuousAt_reframe (π : Fin (h+r*r) → Fin k) (hD : ContinuousAt D b) : ContinuousAt (reframe π D) b := by
  apply continuousAt_pi.mpr
  intro i
  refine Fin.addCases (fun i => ?_) (fun j => ?_) i
  · simp only [reframe,pack,Fin.append_left,base,Function.comp_apply]
    exact (continuous_apply _).continuousAt
  simp only [reframe,pack,Fin.append_right]
  exact (continuous_apply _).continuousAt.comp ((continuous_apply _).continuousAt.comp hD)

theorem specializes_proj {j : ℕ} (π : Fin j → Fin k) {z : Vec k} (hz : Specialization.Specializes b z) :
    Specialization.Specializes (b ∘ π) (z ∘ π) := by
  intro p hp
  have he := hz (MvPolynomial.rename π p)
  rw [MvPolynomial.eval₂_rename,MvPolynomial.eval₂_rename] at he
  exact he hp

/-- Extra variables can record a gauge to a fixed model. Approximate
the entire tuple while preserving all algebraic equations. Restore
a possibly transcendental frame by a continuous rule. -/
theorem reframe_approx (π : Fin (h+r*r) → Fin k) (hI : Saturated (markingSlots h r) p) (ha : Good C a)
    (he : b ∘ π = C.g a) (hD : ContinuousAt D b) (hd : D b = FrameTuple.matrix h r (C.g a))
    {U : Vec k → Prop} (hu : ∀ᶠ z in 𝓝 b, U z) :
    ∃ᶠ t in 𝓝 a, (∀ i, IsAlgebraic ℚ (source C t i)) ∧
      ∃ z, U z ∧ Specialization.Specializes b z ∧ C.g t = reframe π D z := by
  have h₀ : reframe π D b = C.g a := by rw [reframe,he,hd,pack_base_matrix]
  have hf := (continuousAt_reframe π hD).tendsto
  rw [h₀] at hf
  have hg := (retract_continuous C).tendsto (C.g a)
  rw [ha.2.1] at hg
  intro hn
  obtain ⟨z,⟨hu,hg,hn⟩,hz,hs⟩ := mem_closure_iff_nhds.mp (Specialization.algebraic_dense b) _
    (hu.and ((hf.eventually ha.2.2.2).and ((hg.comp hf).eventually hn)))
  have hj := specializes_proj π hs
  rw [he] at hj
  have hp : Specialization.Specializes p (z ∘ π) := fun q hq => hj q (ha.2.2.1.self_of_nhds q hq)
  have hsame : Same (markingSlots h r) (z ∘ π) (reframe π D z) :=
    (same_iff_base _ _).mpr (base_pack _ _).symm
  have hh := hI (z ∘ π) (reframe π D z) hp
  rw [hsame.fill] at hh
  have hr := hg hh
  apply hn
  refine ⟨fun i => ?_,z,hu,hs,hr⟩
  change IsAlgebraic ℚ (base h r (C.g (retract C (reframe π D z))) i)
  rw [hr,reframe,base_pack]
  exact hz _

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
