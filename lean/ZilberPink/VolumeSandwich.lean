import ZilberPink.VolumeGridEnds

/-!
# Order bounds for the grid approximating a radial midpoint
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

variable (a b : X) {r : ℝ}

def band (r : ℝ) := Icc (V.sh (-r) a) (V.sh r a)

theorem mem_band : b ∈ V.band a r ↔ a ≤ V.sh r b ∧ b ≤ V.sh r a := by
  unfold band
  rw [mem_Icc,← (V.sh r).le_iff_le (x := V.sh (-r) a) (y := b),V.add,add_neg_cancel,V.zero]

theorem band_mono : Monotone (V.band a) := fun _ _ h =>
  Icc_subset_Icc (V.order a (neg_le_neg h)) (V.order a h)

theorem exists_band : ∃ r : ℝ, 0 < r ∧ b ∈ V.band a r := by
  obtain ⟨x,hx⟩ := V.cover a b
  obtain ⟨y,hy⟩ := V.cover b a
  refine ⟨|x|+|y|+1,by positivity,(V.mem_band a b).mpr ⟨hx.trans (V.order b ?_),hy.trans (V.order a ?_)⟩⟩ <;>
    linarith only [abs_nonneg x,abs_nonneg y,le_abs_self x,le_abs_self y]

theorem grid_odd_lower (ha : a ≤ V.sh (2*r) b) (h : ℝ) (n : ℕ) :
    V.sh (-r) a ≤ V.grid a b (-r-h) h (2*n+1) := by
  induction n with
  | zero =>
    change V.sh (-r) a ≤ V.pairMeet a b (-r-h+h)
    rw [sub_add_cancel,V.pairMeet_lower a b ha le_rfl]
  | succ n ih =>
    rw [show 2*(n+1)+1=(2*n+1)+2 by omega,grid]
    exact ih.trans le_sup_left

theorem grid_band (hb : b ∈ V.band a (2*r)) {h : ℝ} (hh : 0 ≤ h)
    (n : ℕ) (hn : ((2*n:ℕ):ℝ)*h=2*r) : V.grid a b (-r-h) h (2*n+1) ∈ V.band a r := by
  refine ⟨V.grid_odd_lower a b ((V.mem_band a b).mp hb).1 h n,?_⟩
  have he := (V.grid_bounds a b (l := -r-h) hh (2*n+1)).2
  rw [show -r-h+(2*n+1:ℕ)*h=r by rw [Nat.cast_add,Nat.cast_one,add_mul,hn]; ring] at he
  exact he

end Volume

end
end ZilberPink.Transport
