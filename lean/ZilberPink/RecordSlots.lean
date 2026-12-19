import ZilberPink.RecordData

/-!
# Coordinates for coefficients and the equations they define
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffinePrincipal.Incidence

open PrimeChart MvPolynomial
variable {d n : ℕ}

namespace Slots

variable (F : Finset (Pol d))

abbrev Entry := Σ f : F, ↥f.val.support
abbrev Slot := Fin d ⊕ Entry F
abbrev Labels := Entry F ⊕ ↥F

def coeffAt (b : Entry F) : ℂ := b.1.val.coeff b.2.val

def coords : Slot F → Pol d := Sum.elim X (fun b => C (coeffAt F b))

variable (e : Slot F ≃ Fin n) (t : Slot F → ℕ)

def lift (i : Fin n) : Pol d := coords F (e.symm i) + (t (e.symm i) : Pol d)
def readAt (s : Slot F) : RatPol n := X (e s) - (t s : RatPol n)

theorem lift_slot (v : Vec d) (s : Slot F) :
    write (lift F e t) v (e s) = eval v (coords F s) + (t s : ℂ) := by
  simp [write,lift]

theorem value_read (u : Vec n) (s : Slot F) :
    value u (readAt F e t s) = u (e s) - (t s : ℂ) := by
  simp [readAt]

theorem read_lift (v : Vec d) (s : Slot F) :
    value (write (lift F e t) v) (readAt F e t s) = eval v (coords F s) := by
  rw [value_read,lift_slot,add_sub_cancel_right]

def proj (i : Fin d) : RatPol n := readAt F e t (.inl i)

theorem left (v : Vec d) : read (proj F e t) (write (lift F e t) v) = v := by
  funext i
  simp [read,proj,read_lift,coords]

end Slots

end AffinePrincipal.Incidence
end
end ZilberPink.Coordinates
