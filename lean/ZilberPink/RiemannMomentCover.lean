import ZilberPink.RiemannMomentFamily
import ZilberPink.ParameterClopenCover

/-!
# Constant degree for the entire family of solutions
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Moments
open Coordinates
variable {n d m : ℕ}

variable {Y : Type} [TopologicalSpace Y] (L : Family Y d n m)

theorem Family.fiber (y : Y) : (L.proj ⁻¹' {y}).Finite ∧ (L.proj ⁻¹' {y}).ncard = d := by
  obtain ⟨w,hw⟩ := L.valid y
  obtain ⟨k,hk⟩ := hw.1
  let f := fun i => (⟨(y,w i),hw.satisfies i⟩ : L.Total)
  have hi : Injective f := fun _ _ he => hk (congrArg (fun x => L.v x k) he)
  have hr : L.proj ⁻¹' {y} = range f := by
    ext x
    constructor
    · intro h
      change x.val.1 = y at h
      have hv : Satisfies (L.u y).1 (L.u y).2 (L.v x) := h ▸ x.property
      obtain ⟨i,he⟩ := (hw.satisfies_iff _).mp hv
      exact ⟨i,Subtype.ext (Prod.ext h.symm he)⟩
    rintro ⟨i,rfl⟩
    rfl
  rw [hr]
  exact ⟨finite_range _,by rw [ncard_range_of_injective hi,Nat.card_fin]⟩

theorem Family.cover [T2Space Y] : IsCoveringMap L.proj :=
  Characters.Equation.finite_cover_of_closed
    (Characters.Equation.closed_constant_fibers L.local_homeomorph L.fiber)
    L.local_homeomorph (fun y => (L.fiber y).1)

abbrev Base (d n m : ℕ) (P : Finset ℂ) := ↥(Good (n := n) (m := m) d P)
variable {P : Finset ℂ}

def moving (d n m : ℕ) (P : Finset ℂ) : Family (Base d n m P × punctured P) d n m where
  u := ⟨fun x => (x.1.val,x.2.val),by fun_prop⟩
  valid x := x.1.property _ x.2.property

def plane (a : Base d n m P) : Family (punctured P) d n m where
  u := ⟨fun t => (a.val,t.val),by fun_prop⟩
  valid t := a.property _ t.property

def sheets (a : Base d n m P) : Sheets (plane a).proj :=
  ⟨(plane a).cover,d,(plane a).fiber⟩

end Moments

end
end ZilberPink.RiemannCover
