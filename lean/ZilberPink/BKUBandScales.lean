import ZilberPink.HeightPartial

/-!
# Testing all polynomial budgets at a common precision
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Precision

/-- A statement that becomes harder as the chart budget grows has
a subpower precision threshold exactly when it eventually holds at
every polynomial budget. No monotonicity in the precision is needed. -/
theorem subpower_threshold_iff {P : ℕ → ℕ → Prop}
    (mono : ∀ {b c L}, b ≤ c → P c L → P b L) :
    (∃ H, Subpower atTop H id ∧ ∀ᶠ b : ℕ in atTop, ∀ L ≥ H b, P b L) ↔
      ∀ k : ℕ, ∀ᶠ L : ℕ in atTop, P (L^(k+1)) L := by
  classical
  constructor
  · rintro ⟨H,hH,h⟩ k
    have ht : Tendsto (fun L : ℕ => L^(k+1)) atTop atTop :=
      tendsto_atTop_mono (fun L => Nat.le_pow (by omega)) tendsto_id
    filter_upwards [ht.eventually h,ht.eventually (hH (k+1))] with L hp hL
    exact hp L ((pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega : k+1 ≠ 0)).mp hL)
  intro h
  obtain ⟨N,hN⟩ := eventually_atTop.mp (h 0)
  have hex (b : ℕ) : ∃ t : ℕ, ∀ L > t, P b L := by
    refine ⟨max b N,fun L hL => mono (by omega : b ≤ L) ?_⟩
    simpa using hN L (by omega)
  let T := fun b => Nat.find (hex b)
  have hT (b L) (hl : T b < L) : P b L := Nat.find_spec (hex b) L hl
  have hh (b) (hb : 0 < T b) : ¬ P b (T b) := by
    intro ht
    have hn : ∀ L > T b-1, P b L := by
      intro L hl
      rcases eq_or_lt_of_le (by omega : T b ≤ L) with rfl | hl
      · exact ht
      · exact hT b L hl
    exact (show ¬ T b ≤ T b-1 by omega) (Nat.find_min' (hex b) hn)
  have hs : Subpower atTop T id := by
    rintro (_ | k)
    · simpa using eventually_ge_atTop (1:ℕ)
    obtain ⟨m,hm⟩ := eventually_atTop.mp (h k)
    filter_upwards [eventually_ge_atTop ((m+1)^(k+1))] with b hb
    by_cases ht : T b ≤ m+1
    · exact (Nat.pow_le_pow_left ht _).trans hb
    exact le_of_not_gt (fun he => hh b (by omega) (mono he.le (hm _ (by omega))))
  refine ⟨fun b => T b + 1,hs.add tendsto_id (subpower_const tendsto_id 1),?_⟩
  exact .of_forall fun b L hl => hT b L hl

end
end ZilberPink.Coordinates
