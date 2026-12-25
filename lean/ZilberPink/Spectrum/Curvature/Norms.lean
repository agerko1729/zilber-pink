import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import ZilberPink.Spectrum.Crossing.Distance
import Mathlib.Tactic.Module

/-!
# A maximum principle on the quarter circle

At an interior maximizer, choose the two step costs in proportion
to its coordinates. If the maximum exceeds the boundary bound,
a sufficiently short step along either axis gives a contradiction.
-/

namespace ZilberPink.Spectrum.Curvature
open Set

private theorem radial_max (B : ℝ × ℝ → ℝ) (hc : Continuous B)
    (hh : ∀ z : ℝ, 0 < z → ∀ r s : ℝ, B (z*r, z*s) = z * B (r, s)) :
    ∃ x y : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ x^2 + y^2 = 1 ∧
      ∀ r s : ℝ, 0 < r → 0 < s → B (r, s) ≤ B (x, y) * Real.sqrt (r^2 + s^2) := by
  let C := (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) ∩ {v | v.1^2 + v.2^2 = 1}
  have hC : IsCompact C := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_eq ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)
  obtain ⟨⟨x, y⟩, ⟨⟨hx, hy⟩, he⟩, hm⟩ := hC.exists_isMaxOn ⟨(1, 0), by simp [C]⟩ hc.continuousOn
  refine ⟨x, y, hx.1, hy.1, he, fun r s hr hs => ?_⟩
  let d := Real.sqrt (r^2 + s^2)
  have hd : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have hd' : d^2 = r^2 + s^2 := Real.sq_sqrt (by positivity)
  have hmem : (r/d, s/d) ∈ C := by
    refine ⟨⟨⟨by positivity, (div_le_one hd).mpr ?_⟩, ⟨by positivity, (div_le_one hd).mpr ?_⟩⟩, ?_⟩
    · exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg s))
    · exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg r))
    change (r/d)^2 + (s/d)^2 = 1
    rw [div_pow, div_pow, ← add_div, ← hd', div_self (pow_ne_zero _ hd.ne')]
  have h := mul_le_mul_of_nonneg_left (hm hmem) hd.le
  rw [← hh _ hd, mul_div_cancel₀ _ hd.ne', mul_div_cancel₀ _ hd.ne', mul_comm] at h
  exact h

private theorem step_strict {x y h K L : ℝ} (hu : x^2 + y^2 = 1) (hK : 0 < K) (hp : 0 < h)
    (hl : h < 2*x*(K-L)/K) :
    K * Real.sqrt ((x-h)^2 + y^2) + h * (x*L) < K := by
  have hb : Real.sqrt ((x-h)^2 + y^2) ≤ 1 - x*h + h^2/2 := by
    have he := Real.sq_sqrt (add_nonneg (sq_nonneg (x-h)) (sq_nonneg y))
    nlinarith only [he, hu, sq_nonneg (Real.sqrt ((x-h)^2 + y^2) - 1)]
  have h₁ := mul_le_mul_of_nonneg_left hb hK.le
  have h₂ := mul_lt_mul_of_pos_left ((lt_div_iff₀ hK).mp hl) hp
  linarith only [h₁, h₂]

/-- Homogeneity and the two-direction estimate bound the function
by the Euclidean radius times its common boundary bound. -/
theorem maximum_principle (B : ℝ × ℝ → ℝ) (hc : Continuous B)
    (hh : ∀ z : ℝ, 0 < z → ∀ r s : ℝ, B (z*r, z*s) = z * B (r, s))
    {S : ℝ} (hS : 0 < S) (h₁ : B (1, 0) ≤ Real.sqrt (2*S)) (h₂ : B (0, 1) ≤ Real.sqrt (2*S))
    (step : ∀ r s h δ : ℝ, 0 < r → 0 < s → 0 < h → h < r → h < s → |δ| < S →
      B (r, s) ≤ max (B (r-h, s) + h * Real.sqrt (S+δ)) (B (r, s-h) + h * Real.sqrt (S-δ)))
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    B (r, s) ≤ Real.sqrt (2*S) * Real.sqrt (r^2 + s^2) := by
  obtain ⟨x, y, hx, hy, hu, hm⟩ := radial_max B hc hh
  refine (hm _ _ hr hs).trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
  rcases hx.eq_or_lt with rfl | hx
  · have he : y = 1 := by nlinarith only [hu, hy]
    rwa [he]
  rcases hy.eq_or_lt with rfl | hy
  · have he : x = 1 := by nlinarith only [hu, hx]
    rwa [he]
  let K := B (x, y)
  let L := Real.sqrt (2*S)
  change K ≤ L
  by_contra! hl
  have hK : 0 < K := (Real.sqrt_nonneg _).trans_lt hl
  let δ := S * (x^2 - y^2)
  have hd₁ : S + δ = x^2 * (2*S) := by unfold δ; linear_combination -S * hu
  have hd₂ : S - δ = y^2 * (2*S) := by unfold δ; linear_combination -S * hu
  have hd : |δ| < S := by
    have hp : 0 < S+δ := by rw [hd₁]; positivity
    have hq : 0 < S-δ := by rw [hd₂]; positivity
    exact abs_lt.mpr ⟨by linarith, by linarith⟩
  have hb : 0 < min (min x y) (min (2*x*(K-L)/K) (2*y*(K-L)/K)) := by positivity
  obtain ⟨h, hp, hb⟩ := exists_between hb
  simp only [lt_min_iff] at hb
  obtain ⟨⟨hr', hs'⟩, ⟨hx', hy'⟩⟩ := hb
  have he := step x y h δ hx hy hp hr' hs' hd
  rw [hd₁, hd₂, Real.sqrt_mul (sq_nonneg x), Real.sqrt_mul (sq_nonneg y),
    Real.sqrt_sq hx.le, Real.sqrt_sq hy.le] at he
  refine he.not_gt (max_lt ?_ ?_)
  · have ha := hm _ _ (sub_pos.mpr hr') hy
    exact (add_le_add_left ha _).trans_lt (step_strict hu hK hp hx')
  have ha := hm _ _ hx (sub_pos.mpr hs')
  rw [add_comm] at ha
  exact (add_le_add_left ha _).trans_lt (step_strict ((add_comm _ _).trans hu) hK hp hy')

end ZilberPink.Spectrum.Curvature

/-!
## The parallelogram identity from the crossing inequality

Opposite pairs of terminals give two short steps on the plane of
coefficients of two unit vectors. The maximum principle bounds
any positive weighted sum of the two diagonal lengths. Choosing
the lengths themselves as weights gives the sum of their squares.
-/

namespace ZilberPink.Spectrum.Curvature
local notation "V" => ℝ × ℝ
variable (N : V → ℝ) (hc : Continuous N) (hn : ∀ v, 0 ≤ N v)
  (hh : ∀ (t : ℝ) v, N (t • v) = |t| * N v) (ht : ∀ v w, N (v+w) ≤ N v + N w)
  (hx : Crosses (fun x y => N (x-y)))
include hh

private theorem opposite (v : V) : N (-v) = N v := by simpa using hh (-1) v

private theorem doubled (v : V) : N (v - -v) = 2 * N v := by
  rw [show v - -v = (2:ℝ) • v by module, hh, abs_of_pos two_pos]

private theorem via_opposite (t u c : ℝ) (x y p : V) :
    via (fun a b => N (a-b)) t u c x (-x) y (-y) p (-p) =
      2 * (t * N (x-p) + u * N (y-p) + c * N p) := by
  have he (v : V) : N (-v - -p) = N (v-p) := by
    rw [show -v - -p = -(v-p) by abel, opposite N hh]
  simp only [via, he, doubled N hh]
  ring

include hx in
private theorem signed_step {t u δ : ℝ} (hp : 0 < t) (hq : 0 < u) (hd : |δ| < t^2 + u^2)
    (x y p q : V) :
    t * N x + u * N y ≤
      max (t * N (x-p) + u * N (y-p) + Real.sqrt (t^2+u^2+δ) * N p)
          (t * N (x-q) + u * N (y+q) + Real.sqrt (t^2+u^2-δ) * N q) := by
  have h := hx t u δ hp hq hd x (-x) y (-y) p (-p) q (-q)
  have h' := via_opposite N hh t u (Real.sqrt (t^2+u^2-δ)) x (-y) q
  rw [neg_neg, show -y-q = -(y+q) by abel, opposite N hh] at h'
  rw [via_opposite N hh, h', ← mul_max_of_nonneg _ _ (zero_le_two : (0:ℝ) ≤ 2)] at h
  simp only [doubled N hh] at h
  linarith only [h]

include hc hx in
private theorem unit_bound (a b : V) (ha : N a = 1) (hb : N b = 1)
    {t u r s : ℝ} (hp : 0 < t) (hq : 0 < u) (hr : 0 < r) (hs : 0 < s) :
    t * N (r • a + s • b) + u * N (r • a - s • b) ≤
      Real.sqrt (2*(t^2+u^2)) * Real.sqrt (r^2+s^2) := by
  let B (v : V) := t * N (v.1 • a + v.2 • b) + u * N (v.1 • a - v.2 • b)
  have hk : t + u ≤ Real.sqrt (2*(t^2+u^2)) :=
    Real.le_sqrt_of_sq_le (by nlinarith only [sq_nonneg (t-u)])
  refine maximum_principle B (by unfold B; fun_prop) ?_ (by positivity) ?_ ?_ ?_ hr hs
  · intro z hz x y
    simp only [B, mul_smul, ← smul_add, ← smul_sub, hh, abs_of_pos hz]
    ring
  · simpa [B, ha] using hk
  · simpa [B, opposite N hh, hb] using hk
  intro x y h δ _ _ hpos _ _ hd
  have he := signed_step N hh hx hp hq hd (x • a + y • b) (x • a - y • b) (h • a) (h • b)
  rw [show x • a + y • b - h • a = (x-h) • a + y • b by module,
    show x • a - y • b - h • a = (x-h) • a - y • b by module,
    show x • a + y • b - h • b = x • a + (y-h) • b by module,
    show x • a - y • b + h • b = x • a - (y-h) • b by module,
    hh, hh, abs_of_pos hpos, ha, hb, mul_one] at he
  simpa only [B, mul_comm h] using he

include hc hn ht hx

private theorem upper (v w : V) : N (v+w)^2 + N (v-w)^2 ≤ 2 * (N v^2 + N w^2) := by
  have hplus := pow_le_pow_left₀ (hn (v+w)) (ht v w) 2
  have hminus : N (v-w)^2 ≤ (N v + N w)^2 := by
    apply pow_le_pow_left₀ (hn _) _ 2
    simpa only [sub_eq_add_neg, opposite N hh] using ht v (-w)
  rcases (hn v).eq_or_lt with hz | hr
  · rw [← hz] at hplus hminus ⊢
    linarith only [hplus, hminus]
  rcases (hn w).eq_or_lt with hz | hs
  · rw [← hz] at hplus hminus ⊢
    linarith only [hplus, hminus]
  rcases (hn (v+w)).eq_or_lt with hz | hp
  · rw [← hz]
    nlinarith only [hminus, sq_nonneg (N v - N w)]
  rcases (hn (v-w)).eq_or_lt with hz | hq
  · rw [← hz]
    nlinarith only [hplus, sq_nonneg (N v - N w)]
  have hv (a : V) (ha : 0 < N a) : N ((N a)⁻¹ • a) = 1 := by
    rw [hh, abs_of_pos (inv_pos.mpr ha), inv_mul_cancel₀ ha.ne']
  have he := unit_bound N hc hh hx _ _ (hv v hr) (hv w hs) hp hq hr hs
  simp only [smul_inv_smul₀ hr.ne', smul_inv_smul₀ hs.ne', ← pow_two] at he
  let A := N (v+w)^2 + N (v-w)^2
  let B := N v^2 + N w^2
  have hA : 0 < A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  change A ≤ Real.sqrt (2*A) * Real.sqrt B at he
  have hl := pow_le_pow_left₀ hA.le he 2
  rw [mul_pow, Real.sq_sqrt (mul_nonneg zero_le_two hA.le), Real.sq_sqrt hB] at hl
  change A ≤ 2*B
  apply (mul_le_mul_iff_right₀ hA).mp
  nlinarith only [hl]

theorem parallelogram (v w : V) :
    N (v+w)^2 + N (v-w)^2 = 2 * (N v^2 + N w^2) := by
  refine le_antisymm (upper N hc hn hh ht hx v w) ?_
  have h := upper N hc hn hh ht hx (v+w) (v-w)
  rw [show (v+w) + (v-w) = v - -v by abel, show (v+w) - (v-w) = w - -w by abel,
    doubled N hh, doubled N hh] at h
  linarith only [h]

theorem quadratic_nat (n : ℕ) (v w : V) :
    N ((n:ℝ) • v - w)^2 = ((n:ℝ)^2-n)*N v^2 + (1-(n:ℝ))*N w^2 + n*N (v-w)^2 := by
  induction n using Nat.twoStepInduction with
  | zero => simp [opposite N hh]
  | one => simp
  | more n h₀ h₁ =>
    have h := parallelogram N hc hn hh ht hx ((↑(n+1) : ℝ) • v - w) v
    rw [show ((↑(n+1) : ℝ) • v - w) + v = (↑(n+2) : ℝ) • v - w by push_cast; module,
        show ((↑(n+1) : ℝ) • v - w) - v = (n : ℝ) • v - w by push_cast; module, h₀, h₁] at h
    push_cast at h ⊢
    linarith only [h]

end ZilberPink.Spectrum.Curvature
