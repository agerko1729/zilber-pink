import ZilberPink.TangentApartment
import ZilberPink.ReadingBlock

/-!
# The two-axis apartment hypothesis for readings on a finite alphabet
-/

namespace ZilberPink.Entropy

open Function Set Filter
open scoped Topology
noncomputable section


open Trace.Rectangle HasMidpoints

/-- This is a sufficient geometric input from ADC §§B6 and D2.
    An exact factorization of the uniform label into unread data and
    two read factors has an apartment with the indicated squares. -/
structure ReadingPlanes (Ω X : Type) [Fintype Ω] [MetricSpace X] where
  H : HasMidpoints X
  a : X
  read : ∀ {B : Type} [Fintype B], (Ω → B) → X
  relabel : ∀ {B C : Type} [Fintype B] [Fintype C] (r : Ω → B) (p : B ≃ C),
    read (p ∘ r) = read r
  axes : ∀ {A B C : Type} [Fintype A] [Fintype B] [Fintype C] (L : A × (B × C) ≃ Ω),
    ∃ P : Plane a (Real.log (Fintype.card B)) (Real.log (Fintype.card C)),
      read (fun x => (L.symm x).2.1) = P.p 1 0 ∧ read (fun x => (L.symm x).2.2) = P.p 0 1 ∧
        read (fun x => (L.symm x).2) = P.p 1 1

variable {Ω X B C : Type} [Fintype Ω] [MetricSpace X] [Fintype B] [Fintype C]
  (R : ReadingPlanes Ω X)

def ReadingPlanes.ray (u : Ω → B) := R.H.logPoint R.a (R.read u)

variable [Nonempty B] [Nonempty C]

theorem ReadingPlanes.joint {u : Ω → B} {v : Ω → C} (h : Balanced (fun x => (u x,v x))) :
    dist (R.ray u) (R.ray v)^2 = Real.log (Fintype.card B) + Real.log (Fintype.card C) ∧
    dist (R.ray (fun x => (u x,v x))) (R.ray u)^2 = Real.log (Fintype.card C) := by
  obtain ⟨A,hA,L,hL⟩ := h.frame
  letI := hA
  obtain ⟨P,h₁,h₂,h₃⟩ := R.axes L
  simp only [hL] at h₁ h₂ h₃
  unfold ReadingPlanes.ray
  rw [h₁,h₂,h₃,P.log_square,P.log_square]
  norm_num

end
end ZilberPink.Entropy
