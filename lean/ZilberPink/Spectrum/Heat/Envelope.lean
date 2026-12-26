import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import ZilberPink.RelativeTailDominate
import ZilberPink.Spectrum.Presentations.SamplePanel

/-!
# An integrable bound for both directed tests

A uniform bound on the coefficients of the log-sum-exp estimate
gives exponential decay. Telescoping the second moment of the
residual at integer cuts gives uniform control of quadratic tails.
-/

namespace ZilberPink.Spectrum.Heat
open Transport Filter Set MeasureTheory
open scoped Topology
noncomputable section
variable {C a b t : ℝ}

def envelope (C t : ℝ) := C * Real.exp C * Real.exp (-C⁻¹*t)

theorem envelope_integrable (h : 0 < C) : IntegrableOn (envelope C) (Ioi 0) :=
  (integrableOn_exp_mul_Ioi (neg_neg_of_pos (inv_pos.mpr h)) 0).const_mul _

theorem envelope_limit (h : 0 < C) : Tendsto (envelope C) atTop (𝓝 0) := by
  have ht : Tendsto (fun z : ℝ => -C⁻¹*z) atTop atBot := by
    simpa only [Function.comp_def,neg_mul,id_eq] using
      tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (inv_pos.mpr h))
  unfold envelope
  simpa only [Function.comp_def,mul_zero] using (Real.tendsto_exp_atBot.comp ht).const_mul (C*Real.exp C)

theorem soft_bound (ha : 1 ≤ a) (ha' : a ≤ C) (hb : b ≤ C) (ht : 0 ≤ t) :
    a * Real.log (1 + Real.exp ((b-t)/a)) ≤ envelope C t := by
  have hp := zero_lt_one.trans_le ha
  have hc := hp.trans_le ha'
  have h₁ : b/a ≤ C := (div_le_iff₀ hp).mpr (hb.trans (le_mul_of_one_le_right hc.le ha))
  have h₂ : t/C ≤ t/a := div_le_div_of_nonneg_left ht hp ha'
  have he : (b-t)/a ≤ C + (-C⁻¹*t) := by
    rw [sub_div,neg_mul,inv_mul_eq_div]
    exact sub_le_sub h₁ h₂
  have hl := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp ((b-t)/a) by positivity)
  rw [add_sub_cancel_left] at hl
  rw [envelope,mul_assoc,← Real.exp_add]
  exact (mul_le_mul_of_nonneg_left hl hp.le).trans
    (mul_le_mul ha' (Real.exp_le_exp.mpr he) (Real.exp_pos _).le hc.le)


theorem rate_fit {κ : Type} [Fintype κ] [Nonempty κ] {s τ : ℝ}
    (h : κ → ℝ) (ht : 0 ≤ τ) (hs : 0 < s) (hn : (Fintype.card κ:ℝ) ≤ C)
    (hh : (∑ j, |h j|) + τ/2 ≤ s) :
    s ≤ τ/2 + ∑ j, (2*s + |h j|) ∧ τ/2 + ∑ j, (2*s + |h j|) ≤ (2*C + 1)*s := by
  have h₁ : 1 ≤ (Fintype.card κ:ℝ) := Nat.one_le_cast.mpr Fintype.card_pos
  have h₂ := Finset.sum_nonneg (s:=Finset.univ) fun j _ => abs_nonneg (h j)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right h₁ hs.le,h₂,ht,hs]
  · linarith only [mul_le_mul_of_nonneg_right hn hs.le,hh]

/-- Here s is the signal unit, d the weighted sum of squared
heights and a the coefficient of the tag entropy. -/
theorem switch_envelope (s d : ℝ) (hs : 0 < s) (h₁ : s ≤ a) (h₂ : a ≤ C*s)
    (hd : d ≤ C*(2*s^2)) (ht : 0 ≤ t) :
    (a * Real.log (1 + Real.exp ((d/(2*s)-s*t)/a))) / s ≤ envelope C t := by
  have ha := hs.trans_le h₁
  have hz : (d/(2*s)-s*t)/a = (d/(2*s^2)-t)/(a/s) := by
    field_simp
  rw [hz,mul_div_right_comm]
  exact soft_bound ((le_div_iff₀ hs).mpr (by simpa only [one_mul] using h₁))
    ((div_le_iff₀ hs).mpr h₂) ((div_le_iff₀ (by positivity)).mpr hd) ht

private def tailBound (C : ℝ) (n : ℕ) := 4*envelope C n / (1-Real.exp (-C⁻¹))

private theorem tail_limit (h : 0 < C) : Tendsto (tailBound C) atTop (𝓝 0) := by
  have ht := (envelope_limit h).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  simpa only [Function.comp_def,tailBound,mul_zero,zero_div] using
    (ht.const_mul 4).div_const (1-Real.exp (-C⁻¹))

private theorem tail_step (h : 0 < C) (n : ℕ) :
    tailBound C n - tailBound C (n+1) = 4 * envelope C n := by
  have hn : 1-Real.exp (-C⁻¹) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (inv_pos.mpr h)))).ne'
  unfold tailBound
  rw [← sub_div,div_eq_iff hn]
  simp only [envelope,Nat.cast_add,Nat.cast_one,mul_add,mul_one,Real.exp_add]
  ring

private theorem second_le (P : Law) (hc : 0 < C)
    (h : ∀ t, 0 ≤ t → P.firstAbove t ≤ 2*envelope C t) (n : ℕ) : P.secondAbove n ≤ tailBound C n := by
  let f := fun k : ℕ => P.secondAbove k - tailBound C k
  have hm : Monotone f := monotone_nat_of_le_succ fun k => by
    have he := (P.secondAbove_step (show (0:ℝ) ≤ k by positivity) (show (k:ℝ) ≤ k+1 by linarith)).1
    unfold f
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [he,h k (Nat.cast_nonneg _),tail_step hc k]
  have ht : Tendsto f atTop (𝓝 0) := by
    simpa only [Function.comp_def,sub_zero] using
      (P.secondAbove_zero_limit.comp tendsto_natCast_atTop_atTop).sub (tail_limit hc)
  exact sub_nonpos.mp (ge_of_tendsto ht ((eventually_ge_atTop n).mono fun _ hi => hm hi))

theorem small_tails {ι : Type*} {l : Filter ι} {P : ι → Law} (hc : 0 < C)
    (h : ∀ᶠ i in l, ∀ t, 0 ≤ t → (P i).firstAbove t ≤ 2*envelope C t) : SmallTails l P := by
  intro ε hε
  obtain ⟨n,hn⟩ := ((tail_limit hc).eventually (gt_mem_nhds (show 0 < ε/4 by positivity))).exists
  refine ⟨2*n,h.mono fun i hi => ?_⟩
  rw [Nat.cast_mul,Nat.cast_ofNat]
  linarith only [(P i).quadraticTail_le_above (s:=n) (Nat.cast_nonneg _),second_le (P i) hc hi n,hn]

end
end ZilberPink.Spectrum.Heat

/-!
## The quadratic cost of the heated factors

Both the heights and the signal in a sampled panel are multiplied
by the square root of the replica parameter. The bound on their
ratio is independent of the sample and of the replica count.
Factors at zero height need no dimension bound. See Appendix A.2.
-/

namespace ZilberPink.Spectrum.Presentation
open Adelic NumberField Thermal Filter
noncomputable section
variable {α : Type*} {L : Ultrafilter α} {γ : Type}

def Panel.Heated [Fintype γ] (P : Panel L γ) (C : ℝ) :=
  ∀ᶠ i in (L : Filter α), (Fintype.card (P.read i).κ : ℝ) ≤ C ∧
    (∑ j, ((P.read i).h j)^2 * Real.log (Fintype.card ((P.read i).D j))) ≤ C * P.R^2

namespace Layout
variable {K : Type} [Field K]

def hot (S : Layout K γ) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => S.h j ≠ 0), Real.log (Fintype.card (S.D j))

/-- Bounds on one layout before choosing a place or evaluation. -/
structure Heated (S : Layout K γ) (t : Scale) (n B C R : ℝ) : Prop where
  sites : (Fintype.card S.κ : ℝ) ≤ C
  signal : t.signal ≤ C*R
  height : ∀ j, |S.h j| ≤ C * temperature n B * t.k
  count : (temperature n B)^2 * S.hot ≤ C*t.r

variable [NumberField K] [Scaling K] [IsTotallyComplex K] [Fintype γ] {t : Scale}
    {B : α → ℕ} {n R C : ℝ} (S : α → Layout K γ) (p : ∀ i, MatrixRun K t (B i))
    (hB : Tendsto B (L : Filter α) atTop) (hs : Small L B S)
    (hn : 0 < n) (hr : 0 < R) (z : ∀ i, (p i).experiment.Ω)

open private Adelic.scaled_quadratic from ZilberPink.Spectrum.Volumes.Gathering in
theorem panel_heated (hC : 1 ≤ C) (h : ∀ᶠ i in (L : Filter α), (S i).Heated t n (B i) C R) :
    (panel S p hB hs hn hr z).Heated (C^5) := by
  filter_upwards [h] with i hi
  refine ⟨hi.sites.trans (by simpa using pow_le_pow_right₀ hC (show 1 ≤ 5 by decide)),?_⟩
  have hh := Adelic.scaled_quadratic (b:=Real.sqrt n) t
    (fun j => Real.log_natCast_nonneg (Fintype.card ((S i).D j))) hi.height hi.count
  calc
    _ ≤ C^3 * (Real.sqrt n * t.signal)^2 := hh
    _ ≤ C^3 * (Real.sqrt n * (C*R))^2 := by
      gcongr
      · exact mul_nonneg (Real.sqrt_nonneg _) t.signal_pos.le
      · exact hi.signal
    _ = C^5 * (Real.sqrt n * R)^2 := by ring

end Layout
end
end ZilberPink.Spectrum.Presentation

namespace ZilberPink.CauchyGate.WireProgram.Cloud
open FrameTaylor Trace Entropy Thermal Spectrum.Presentation
noncomputable section
set_option synthInstance.maxSize 4096
variable {γ : Type} {L : FieldOfConstants}
    (D : Type) [Fintype D] [DecidableEq D] (t s N d c : ℕ) [NeZero d]
    (slot : Fin 4) (σ : L →+* ℂ) (y : Channel c → ℝ)
    (V : γ → Matrix (Fin (Fintype.card (Index D t s N d c)))
      (Fin (Fintype.card (Index D t s N d c))) L)
    (hV : ∀ j, (V j).det = 1)

/-- The main bits and the modes are at zero height. Only the external
bits enter the normalized log dimension, even before the cloud limit. -/
theorem query_heated (u : Scale) {n B : ℕ} (hn : 0 < n) (hb : 0 < B) (hN : N = n*B)
    {C R : ℝ} (hc : (((c+1)*8+1 : ℕ) : ℝ) ≤ C) (hr : u.signal ≤ C*R)
    (hy : ∀ j, |y j| ≤ C*temperature n B*u.k)
    (hhot : (Fintype.card (Wire D) * ((c+1)*8*s) : ℕ)*Real.log 2 ≤ C*u.r) :
    (queryLayout D t s N d c slot σ y V hV).Heated u n B C R := by
  refine ⟨?_,hr,?_,?_⟩
  · change (Fintype.card (Option (Channel c)):ℝ) ≤ C
    rwa [Fintype.card_option,channel_card]
  · rintro (_|j)
    · change |(0:ℝ)| ≤ _
      rw [abs_zero]
      exact (abs_nonneg _).trans (hy (0,0,false))
    exact hy j
  have he : (queryLayout D t s N d c slot σ y V hV).hot = heated D t s N d c y :=
    Finset.sum_congr rfl fun j _ => parts_log D t s N d c (NeZero.pos d) j
  rw [he,hN]
  exact (heated_budget D t s n c hn hb (NeZero.pos d) y).trans hhot

end
end ZilberPink.CauchyGate.WireProgram.Cloud
