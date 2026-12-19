import ZilberPink.VolumeGridStep

/-!
# The two endpoint values of the interleaved grid estimate
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

variable (a b z : X) {l h R : ℝ}

theorem pairMeet_lower (ha : a ≤ V.sh (2*R) b) (hl : l ≤ -R) :
    V.pairMeet a b l = V.sh l a := by
  apply inf_eq_left.mpr
  refine ((V.sh l).monotone ha).trans ?_
  rw [V.add]
  exact V.order b (by linarith)

theorem pairMeet_upper (hb : b ≤ V.sh (2*R) a) (hl : R ≤ l) :
    V.pairMeet a b l = V.sh (-l) b := by
  apply inf_eq_right.mpr
  refine ((V.sh (-l)).monotone hb).trans ?_
  rw [V.add]
  exact V.order a (by linarith)

/-- Each square in the sum is measured from the same test point z. -/
theorem grid_estimate (ha : a ≤ V.sh (2*R) b) (hb : b ≤ V.sh (2*R) a) (hh : 0 ≤ h)
    (n : ℕ) (hn : (n:ℝ)*h=2*R) :
    V.E (V.grid a b (-R-h) h n) z + V.E (V.grid a b (-R-h) h (n+1)) z ≤
      V.E a z + V.E b z - V.E a b / 2 + 2*h*(V.v z-V.v a+R) + h^2 := by
  have hp : Antitone (V.potential a b z (-R-h) h) :=
    antitone_nat_of_succ_le (V.grid_step a b z _ hh)
  have he := hp (Nat.zero_le n)
  have ht := V.U_reverse a b (- (2*R))
  rw [neg_neg,V.U_zero b a ha,add_zero] at ht
  unfold potential at he
  rw [show -R-h+(n+1:ℕ)*h=R by push_cast; linarith,
    show -R-h+(0+1:ℕ)*h= -R by push_cast; ring] at he
  dsimp only at he
  rw [V.pairMeet_upper a b hb le_rfl,V.U_zero a b hb,zero_div,sub_zero,
    grid,grid,show -R-h+h= -R by ring,
    V.pairMeet_lower a b ha (show -R-h ≤ -R by linarith),neg_neg,mul_neg,ht] at he
  simp only [V.E_shift] at he
  linarith only [he]

end Volume

end
end ZilberPink.Transport
