import ZilberPink.RealSamplingLex

/-!
# A positive slack coordinate gives a compact maximization problem
-/

namespace ZilberPink.Precision.RealSampling

open Filter Coordinates Metric
open scoped Topology
noncomputable section

variable {n : ℕ} {ι : Type} (S : Set (Vec n)) (q : ι → Vec n → ℝ)

structure Slack (y : Vec (n+1)) : Prop where
  real : star y = y
  mem : Fin.tail y ∈ S
  pos : 0 < (y 0).re
  upper : (y 0).re ≤ 1
  size : ∀ i : Fin n, (y 0).re * (y i.succ).re ^ 2 ≤ 1
  tests : ∀ i, (y 0).re ≤ q i (Fin.tail y)

theorem slack_nonempty [Finite ι] {x : Vec n} (hr : star x = x) (hx : x ∈ S) (hq : ∀ i, 0 < q i x) :
    ∃ y, Slack S q y := by
  have h (i : Fin n) : ∀ᶠ t : ℝ in 𝓝 0, t * (x i).re ^ 2 ≤ 1 := by
    have hc : Continuous (fun t : ℝ => t * (x i).re ^ 2) := continuous_id.mul continuous_const
    exact hc.continuousAt.eventually (eventually_le_nhds (by simp))
  have he : ∀ᶠ t : ℝ in 𝓝 0, t ≤ 1 ∧ (∀ i : Fin n, t * (x i).re ^ 2 ≤ 1) ∧ ∀ i, t ≤ q i x :=
    (eventually_le_nhds zero_lt_one).and ((eventually_all.mpr h).and (eventually_all.mpr fun i => eventually_le_nhds (hq i)))
  obtain ⟨t,ht,h₁,h₂,h₃⟩ := (eventually_mem_nhdsWithin.and (he.filter_mono nhdsWithin_le_nhds) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), _).exists
  refine ⟨Fin.cons (t:ℂ) x,?_,hx,ht,h₁,h₂,h₃⟩
  exact funext (Fin.cases (by simp) (fun i => congrFun hr i))

theorem continuous_tail : Continuous (Fin.tail : Vec (n+1) → Vec n) := continuous_pi fun i => continuous_apply i.succ

private theorem norm_real_value {z : ℂ} (hz : star z = z) : ‖z‖ = |z.re| := by
  have ht := congrArg Complex.im hz
  change -z.im = z.im at ht
  have he : (z.re:ℂ) = z := Complex.ext rfl (by change 0 = z.im; linarith)
  rw [← he,Complex.norm_real,Real.norm_eq_abs,Complex.ofReal_re]

theorem slack_compact (hq : ∀ i, Continuous (q i)) {c : ℝ} (hc : 0 < c)
    (hS : IsClosed {x ∈ S | ∀ i, c ≤ q i x}) : IsCompact {y | c ≤ (y 0).re ∧ Slack S q y} := by
  let T := {y | c ≤ (y 0).re ∧ Slack S q y}
  have he : T = {y : Vec (n+1) | star y = y} ∩ (Fin.tail ⁻¹' {x ∈ S | ∀ i, c ≤ q i x}) ∩
      {y | c ≤ (y 0).re} ∩ {y | (y 0).re ≤ 1} ∩ {y | ∀ i : Fin n, (y 0).re * (y i.succ).re ^ 2 ≤ 1} ∩
      {y | ∀ i, (y 0).re ≤ q i (Fin.tail y)} := by
    ext y
    constructor
    · rintro ⟨hc,h⟩
      exact ⟨⟨⟨⟨⟨h.real,h.mem,fun i => hc.trans (h.tests i)⟩,hc⟩,h.upper⟩,h.size⟩,h.tests⟩
    rintro ⟨⟨⟨⟨⟨hr,hm,_⟩,hl⟩,hu⟩,hs⟩,ht⟩
    exact ⟨hl,hr,hm,hc.trans_le hl,hu,hs,ht⟩
  have h (i : Fin (n+1)) : Continuous (fun y : Vec (n+1) => (y i).re) := Complex.continuous_re.comp (continuous_apply i)
  have ht : IsClosed T := by
    rw [he]
    refine (((((isClosed_eq continuous_star continuous_id).inter (hS.preimage continuous_tail)).inter
      (isClosed_le continuous_const (h 0))).inter (isClosed_le (h 0) continuous_const)).inter ?_).inter ?_
    · rw [Set.setOf_forall]
      exact isClosed_iInter fun i => isClosed_le ((h 0).mul ((h i.succ).pow 2)) continuous_const
    rw [Set.setOf_forall]
    exact isClosed_iInter fun i => isClosed_le (h 0) ((hq i).comp continuous_tail)
  apply (isCompact_closedBall (0 : Vec (n+1)) (1 + 1/c)).of_isClosed_subset ht
  rintro y ⟨hl,hy⟩
  rw [mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  rw [norm_real_value (congrFun hy.real i)]
  induction i using Fin.cases with
  | zero => exact (le_of_eq (abs_of_pos hy.pos)).trans (hy.upper.trans (le_add_of_nonneg_right (by positivity)))
  | succ i =>
    have he : (y i.succ).re ^ 2 ≤ 1/c := (le_div_iff₀ hc).mpr (by
      rw [mul_comm]
      exact (mul_le_mul_of_nonneg_right hl (sq_nonneg _)).trans (hy.size i))
    rw [abs_le]
    constructor <;> nlinarith only [he,sq_nonneg ((y i.succ).re + 1),sq_nonneg ((y i.succ).re - 1)]

theorem exists_slack_max (hq : ∀ i, Continuous (q i))
    (hS : ∀ c : ℝ, 0 < c → IsClosed {x ∈ S | ∀ i, c ≤ q i x}) (h : ∃ y, Slack S q y) :
    ∃ y, Slack S q y ∧ LexMax {z | Slack S q z} y := by
  obtain ⟨z,hz⟩ := h
  obtain ⟨y,⟨hl,hy⟩,hh⟩ := exists_lexMax (slack_compact S q hq hz.pos (hS _ hz.pos)) ⟨z,le_rfl,hz⟩
  refine ⟨y,hy,fun i w hw he => ?_⟩
  by_cases ht : (z 0).re ≤ (w 0).re
  · exact hh i w ⟨ht,hw⟩ he
  rcases eq_or_ne i 0 with rfl | hn
  · exact (le_of_not_ge ht).trans hl
  rw [he 0 (Fin.pos_iff_ne_zero.mpr hn)] at ht
  exact (ht hl).elim

end
end ZilberPink.Precision.RealSampling
