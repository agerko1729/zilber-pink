import ZilberPink.RecordExpand
import ZilberPink.RecordEquations

/-!
# Every closed irreducible input admits a rational recording
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffinePrincipal.Incidence

open PrimeChart MvPolynomial
variable {d n : ℕ}

namespace Slots

variable (F : Finset (Pol d)) (e : Slot F ≃ Fin n) (t : Slot F → ℕ)

theorem right (u : Vec n) (h : ∀ j, value u (scalar F e t j) = target F j) :
    write (lift F e t) (read (proj F e t) u) = u := by
  funext i
  obtain ⟨s,rfl⟩ := e.surjective i
  rw [lift_slot]
  have he : eval (read (proj F e t) u) (coords F s) = value u (readAt F e t s) := by
    cases s with
    | inl a => simp [coords,read,proj]
    | inr b =>
      rw [coords,Sum.elim_inr,eval_C]
      exact (h (.inl b)).symm
  rw [he,value_read,sub_add_cancel]

end Slots

theorem exists_recording {p : Pol d} {hp : p ≠ 0} (Y : Subvariety (obj p hp).X) :
    Nonempty (Recording p hp Y) := by
  classical
  obtain ⟨F,hF⟩ := finite_equations Y.isClosed
  let e := Fintype.equivFin (Slots.Slot F)
  obtain ⟨x,hx⟩ := Y.isIrreducible.1
  choose t ht using fun s : Slots.Slot F => shift_good (eval (back p x).val (Slots.coords F s))
  refine ⟨⟨_,Slots.Labels F,inferInstance,Slots.proj F e t,Slots.lift F e t,
    Slots.scalar F e t,Slots.target F,Slots.left F e t,fun y => (hF y).trans
      (Slots.test F e t _).symm,Slots.right F e t,x,hx,fun i => ?_⟩⟩
  obtain ⟨s,rfl⟩ := e.surjective i
  rw [Slots.lift_slot]
  exact ht s

end AffinePrincipal.Incidence
end
end ZilberPink.Coordinates
