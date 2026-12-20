import ZilberPink.ScalarOrbitKernel

/-! Every dyadic reading in a whole ball is attained at every finite precision. -/

namespace ZilberPink.ScalarOrbit

open Set Filter Function Arithmetic Trace
open scoped Topology
noncomputable section

variable {r : ℕ} {G Γ Y : Type} [Group G] [Group Γ] [Group Y] [TopologicalSpace Y]

private theorem two_choices {x y z : ℤ_[2]} {n : ℕ} (hy : red n y = red n x)
    (hz : red n z = red n x) (hne : red (n+1) y ≠ red (n+1) x) :
    red (n+1) z = red (n+1) x ∨ red (n+1) z = red (n+1) y := by
  rw [←sub_eq_zero,←map_sub,red_zero_iff] at hy hz
  obtain ⟨a,ha⟩ := hy
  obtain ⟨b,hb⟩ := hz
  have h : red 1 a ≠ 0 := by
    intro hu
    apply hne
    rw [←sub_eq_zero,←map_sub,ha]
    simpa only [map_zero,mul_zero] using scaled_red n 1 (y := 0) (by simpa using hu)
  have hs : red 1 b = 0 ∨ red 1 b = red 1 a := by
    exact (show ∀ u v : ZMod 2, u ≠ 0 → v = 0 ∨ v = u by decide) _ _ h
  rcases hs with hu | hu
  · left
    rw [←sub_eq_zero,←map_sub,hb]
    simpa only [map_zero,mul_zero] using scaled_red n 1 (y := 0) (by simpa using hu)
  right
  have hv := scaled_red n 1 hu
  rw [←hb,←ha,map_sub,map_sub] at hv
  exact sub_left_inj.mp hv

variable (α : Γ →* MulAut Y) (hc : ∀ b, Continuous (α b)) (ρ : Rep Y r)
    (ht : Continuous (traceFn ρ))
local notation "χ" => traceFn ρ

include ht in
theorem next_digit {b g : Γ} (hg : g ∈ (perm α hc r).ker) {n : ℕ} {y : Y}
    (h : Moves α ρ b n y) {z : ℤ_[2]} (hz : red n z = red n (χ (α g y))) :
    red (n+1) z = red (n+1) (χ (α g y)) ∨ red (n+1) z = red (n+1) (χ (α (b*g) y)) := by
  have he := lower_precision (show n+1 ≤ n+2 by omega) (increment α hc ρ ht hg h.1 y)
  have he' : red (n+1) (χ (α (b*g) y)) ≠ red (n+1) (χ (α g y)) := by
    intro hh
    rw [map_sub,map_sub,hh,sub_self] at he
    exact h.2 (sub_eq_zero.mp he.symm)
  have h' := h.1 (α g y)
  rw [map_mul] at he' ⊢
  exact two_choices h' hz he'

include ht in
theorem fills_ball {b : Γ} (hb : b ∈ (perm α hc r).ker) {n : ℕ} {y : Y}
    (h : Moves α ρ b n y) (z : ℤ_[2]) (hz : red n z = red n (χ y)) (k : ℕ) :
    ∃ j : ℕ, j < 2^k ∧ red (n+k) z = red (n+k) (χ (α (b^j) y)) := by
  induction k with
  | zero =>
    refine ⟨0,by simp,?_⟩
    rw [Nat.add_zero,pow_zero,map_one]
    exact hz
  | succ k ih =>
    obtain ⟨j,hj,he⟩ := ih
    rw [←Nat.add_assoc,pow_succ]
    rcases next_digit α hc ρ ht ((perm α hc r).ker.pow_mem hb j) (powers α hc ρ ht hb h k) he with h₁ | h₂
    · exact ⟨j,by omega,h₁⟩
    exact ⟨2^k+j,by omega,by rwa [pow_add b]⟩

def readings (y : Y) (m : ℕ) : Set (ZMod (2^m)) := range (fun g => red m (χ (α g y)))

include ht in
theorem count_readings {b : Γ} (hb : b ∈ (perm α hc r).ker) {n : ℕ} {y : Y}
    (h : Moves α ρ b n y) (k : ℕ) : 2^k ≤ (readings α ρ y (n+k)).ncard := by
  let f := fun a : ZMod (2^k) => χ y + 2^n * (a.val:ℤ_[2])
  have hh (a) : red n (f a) = red n (χ y) := by
    rw [←sub_eq_zero,←map_sub,red_zero_iff]
    exact ⟨a.val,add_sub_cancel_left _ _⟩
  have hm (a) : red (n+k) (f a) ∈ readings α ρ y (n+k) := by
    obtain ⟨j,_,hj⟩ := fills_ball α hc ρ ht hb h _ (hh a) k
    exact ⟨b^j,hj.symm⟩
  let g := fun a => (⟨red (n+k) (f a),hm a⟩ : readings α ρ y (n+k))
  have hi : Injective g := by
    intro a b he
    have ht' : red (n+k) (f a) = red (n+k) (f b) := congrArg Subtype.val he
    simp only [f,map_add,add_right_inj,scaled_iff,map_natCast,ZMod.natCast_zmod_val] at ht'
    exact ht'
  have hc' := Nat.card_le_card_of_injective g hi
  rwa [Nat.card_eq_fintype_card,ZMod.card] at hc'

end
end ZilberPink.ScalarOrbit
