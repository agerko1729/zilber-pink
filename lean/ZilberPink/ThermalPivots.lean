import ZilberPink.ThermalSpectrum
import Mathlib.Combinatorics.Pigeonhole

namespace ZilberPink.Thermal

open Set Function Filter
open scoped Topology
noncomputable section

abbrev Word (p q : ℕ) := Fin p → Fin q
abbrev Counts (p q : ℕ) := Fin q → Fin (p+1)

def count {p q : ℕ} (v : Word p q) (j : Fin q) : Fin (p+1) :=
  ⟨(Finset.univ.filter (fun i => v i = j)).card,by
    apply Nat.lt_succ_of_le
    simpa only [Finset.card_univ,Fintype.card_fin] using Finset.card_filter_le Finset.univ (fun i => v i = j)⟩

def multiplicity {p q : ℕ} (x : Counts p q) : ℕ :=
  (Finset.univ.filter (fun v : Word p q => count v = x)).card

/-- Some count sector contains at least the average number of pivot words. -/
theorem pivot_count (p q : ℕ) (hq : 0 < q) :
    ∃ x : Counts p q, 0 < multiplicity x ∧
      p * Real.log q ≤ Real.log (multiplicity x) + q * Real.log (p+1) := by
  let B := (q:ℝ)^p / ((p:ℝ)+1)^q
  have hb : 0 < B := by unfold B;positivity
  have ht : Fintype.card (Counts p q) • B ≤ (Fintype.card (Word p q):ℝ) := by
    simp only [Counts,Word,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
    exact le_of_eq (mul_div_cancel₀ _ (by positivity))
  obtain ⟨x,hx⟩ := Fintype.exists_le_card_fiber_of_nsmul_le_card (count (p := p) (q := q)) ht
  change B ≤ (multiplicity x:ℝ) at hx
  refine ⟨x,Nat.cast_pos.mp (hb.trans_le hx),?_⟩
  have hl := Real.log_le_log hb hx
  unfold B at hl
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow] at hl
  linarith only [hl]

/-- The geometric input is the direct-sum lower bound on the pivot sectors. -/
theorem floor_of_pivots {I : Type*} {gamma : ℝ → I → ℝ} {floor : ℝ} {q : ℕ}
    (hq : 0 < q) (h : ∀ a, 0 < a → ∀ p, 0 < p → ∀ x : Counts p q, 0 < multiplicity x →
      ∃ i, floor + a*(Real.log (multiplicity x)/p - Real.log q) ≤ gamma a i)
    (a : ℝ) (ha : 0 < a) (ε : ℝ) (he : 0 < ε) : ∃ i, floor - ε < gamma a i := by
  obtain ⟨p,hp,hs⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((log_sector_cost (a*q)).eventually (gt_mem_nhds he))).exists
  obtain ⟨x,hx,hl⟩ := pivot_count p q hq
  obtain ⟨i,hi⟩ := h a ha p hp x hx
  refine ⟨i,lt_of_lt_of_le ?_ hi⟩
  have hr : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
  field_simp at hs ⊢
  linarith only [hs,mul_le_mul_of_nonneg_left hl ha.le]

/-- Hub transport and a lower bound, for example from the full-rank
pivots, suffice to take the pointwise local volume limit. -/
theorem exists_volume {Ω : Type*} (F : ℝ → Ω → ℝ)
    (hm : ∀ {a b}, 0 < a → a ≤ b → ∀ x, F b x ≤ F a x)
    (hl : ∀ x, ∃ c, ∀ a, 0 < a → c ≤ F a x) :
    ∃ v : Ω → ℝ, ∀ x, Tendsto (fun h => F h x) atTop (𝓝 (v x)) := by
  choose c hc using hl
  let D (x : Ω) : Spectrum Unit :=
    { gamma := fun a _ => F a x
      hub := fun ha hab _ => hm ha hab x
      upper := fun a _ => ⟨F a x,by rintro _ ⟨i,rfl⟩;rfl⟩
      floor := c x
      lower := fun a ha ε he => ⟨(),(sub_lt_self _ he).trans_le (hc x a ha)⟩ }
  refine ⟨fun x => (D x).center,fun x => (D x).tendsto_center.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 0] with a ha
  exact le_antisymm ((D x).height_le ha fun _ => le_rfl) ((D x).le_height ha ())

end
end ZilberPink.Thermal
