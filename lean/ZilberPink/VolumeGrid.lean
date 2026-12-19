import ZilberPink.VolumeThreshold

/-!
# Two interleaved sequences of joins approximating a midpoint
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

variable (a b : X)

def pairMeet (x : ℝ) := V.sh x a ⊓ V.sh (-x) b

theorem pairMeet_value (x : ℝ) : V.v (V.pairMeet a b x) = V.v b - x - V.F a b (2*x) := by
  have he := V.valuation (V.sh x a) (V.sh (-x) b)
  have ht := V.F_shift a b x (-x) 0
  rw [show 0+x- -x=2*x by ring] at ht
  change V.gain (V.sh 0 (V.sh x a)) (V.sh (-x) b) = _ at ht
  rw [V.zero,gain] at ht
  rw [V.unit (-x)] at he
  unfold pairMeet
  linarith only [he,ht]

/-- Successive even and odd indices form two separate chains. -/
def grid (l h : ℝ) : ℕ → X
  | 0 => V.pairMeet a b l
  | 1 => V.pairMeet a b (l+h)
  | n+2 => grid l h n ⊔ V.pairMeet a b (l+(n+2:ℕ)*h)

variable {l h : ℝ}

theorem grid_bounds (hh : 0 ≤ h) (n : ℕ) :
    V.pairMeet a b (l+n*h) ≤ V.grid a b l h n ∧ V.grid a b l h n ≤ V.sh (l+n*h) a := by
  induction n using Nat.twoStepInduction with
  | zero => simp [grid,pairMeet]
  | one => simp [grid,pairMeet]
  | more n ih _ =>
    rw [grid]
    exact ⟨le_sup_right,sup_le (ih.2.trans (V.order a (by push_cast; linarith))) inf_le_left⟩

theorem grid_meet (hh : 0 ≤ h) (n : ℕ) :
    V.grid a b l h n ⊓ V.pairMeet a b (l+(n+2:ℕ)*h) = V.sh (-h) (V.pairMeet a b (l+(n+1:ℕ)*h)) := by
  obtain ⟨hi,hi'⟩ := V.grid_bounds a b (l := l) hh n
  unfold pairMeet
  rw [(V.sh (-h)).map_inf,V.add,V.add,
    show -h+(l+(n+1:ℕ)*h)=l+n*h by push_cast; ring,
    show -h+ -(l+(n+1:ℕ)*h)= -(l+(n+2:ℕ)*h) by push_cast; ring]
  have ht : l+n*h ≤ l+(n+2:ℕ)*h := by push_cast; linarith
  exact le_antisymm (inf_le_inf hi' inf_le_right)
    (le_inf ((inf_le_inf le_rfl (V.order b (neg_le_neg ht))).trans hi)
      (inf_le_inf (V.order a ht) le_rfl))

end Volume

end
end ZilberPink.Transport
