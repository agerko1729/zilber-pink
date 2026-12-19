import ZilberPink.RelativePuncturesBranches

/-!
# Moving a finite set of punctures

A displacement supported in disjoint disks around the old
centers translates smaller disks exactly. When new centers
are close enough, a new center has a unique preimage.
-/

namespace ZilberPink.PathCover.Slide

open Set Function

noncomputable section

def cap (r : ℝ) (x y : ℂ) : ℝ := min 1 (max 0 ((4*r - dist x y) / r))

variable {r : ℝ} (hr : 0 < r) {x y z : ℂ}

include hr in
private theorem cap_one (h : dist x y ≤ 3*r) : cap r x y = 1 := by
  exact min_eq_left (le_max_of_le_right ((le_div_iff₀ hr).mpr (by linarith)))

include hr in
private theorem cap_zero (h : 4*r ≤ dist x y) : cap r x y = 0 := by
  unfold cap
  rw [max_eq_left (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hr.le),min_eq_right zero_le_one]

def move (r : ℝ) (P Q : Finset ℂ) (z : ℂ) : ℂ :=
  z + ∑ x ∈ P, ∑ y ∈ Q, (cap r x z * cap r x y) • (y-x)

def Apart (r : ℝ) (P : Finset ℂ) : Prop := ∀ x ∈ P, ∀ y ∈ P, x ≠ y → 8*r < dist x y

def Close (r : ℝ) (P Q : Finset ℂ) : Prop := ∀ x ∈ P, ∃ y ∈ Q, dist x y < r

variable {P Q : Finset ℂ} (hP : Apart r P) (hQ : Apart r Q) (hC : Close r P Q)

include hr hP hQ in
private theorem nearby (hx : x ∈ P) (hy : y ∈ Q) (hxy : dist x y < r) (hz : dist x z < 4*r) :
    move r P Q z = z + cap r x z • (y-x) := by
  unfold move
  rw [Finset.sum_eq_single x,Finset.sum_eq_single y,cap_one hr (hxy.le.trans (by linarith)),mul_one]
  · intro u hu hne
    have h := hQ u hu y hy hne
    have ht := dist_triangle u x y
    rw [dist_comm u x] at ht
    rw [cap_zero hr (by linarith : 4*r ≤ dist x u),mul_zero,zero_smul]
  · exact fun h => (h hy).elim
  · intro u hu hne
    have h := hP u hu x hx hne
    have ht := dist_triangle u z x
    rw [dist_comm z x] at ht
    rw [cap_zero hr (by linarith : 4*r ≤ dist u z)]
    simp
  · exact fun h => (h hx).elim

include hr hP hQ hC in
private theorem displacement (z : ℂ) : dist (move r P Q z) z < r := by
  by_cases he : ∃ x ∈ P, dist x z < 4*r
  · obtain ⟨x,hx,hz⟩ := he
    obtain ⟨y,hy,hxy⟩ := hC x hx
    rw [nearby hr hP hQ hx hy hxy hz,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (show 0 ≤ cap r x z from le_min zero_le_one (le_max_left ..)),← dist_eq_norm,dist_comm y x]
    exact (mul_le_of_le_one_left dist_nonneg (min_le_left ..)).trans_lt hxy
  push Not at he
  have hm : move r P Q z = z := by
    unfold move
    rw [Finset.sum_eq_zero (fun x hx => by rw [cap_zero hr (he x hx)]; simp),add_zero]
  rw [hm,dist_self]
  exact hr

include hr hP hQ hC in
theorem eq_iff (hx : x ∈ P) (hy : y ∈ Q) (hxy : dist x y < r) (z : ℂ) :
    move r P Q z = y ↔ z = x := by
  constructor
  · intro h
    have hb := displacement hr hP hQ hC z
    rw [h] at hb
    have ht := dist_triangle x y z
    rw [nearby hr hP hQ hx hy hxy (by linarith),cap_one hr (by linarith),one_smul] at h
    linear_combination h
  intro he
  subst z
  rw [nearby hr hP hQ hx hy hxy (by simpa using hr),cap_one hr (by simpa using hr.le),one_smul]
  abel

include hr hP in
theorem same (z : ℂ) : move r P P z = z := by
  unfold move
  suffices ∀ x ∈ P, ∀ y ∈ P, (cap r x z * cap r x y) • (y-x) = 0 by
    rw [Finset.sum_eq_zero (fun x hx => Finset.sum_eq_zero (this x hx)),add_zero]
  intro x hx y hy
  by_cases he : x = y
  · simp [he]
  have h := hP x hx y hy he
  rw [cap_zero hr (by linarith : 4*r ≤ dist x y),mul_zero,zero_smul]

end
end ZilberPink.PathCover.Slide
