import ZilberPink.ADEEntries
import ZilberPink.ADEScalars
import ZilberPink.ADEDenominator

/-! # Weight of integral matching matrices and transported logarithms -/

namespace ZilberPink.Coordinates.SplitLimit.GradedEnd

open Matrix Filter
open scoped Topology

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {α : Type}
    {E F : GradedEnd w a} {l : Ultrafilter α} {t s : α → ℂ} {e : α → RationalChange r}
    (h : E.Match F (l:Filter α) t s e)

include h

theorem Match.small_weight (hr : Tendsto (fun b => y (t b) / y (s b)) (l:Filter α) (𝓝 0)) :
    ∀ᶠ b in (l:Filter α), F.R (e b) ∈ E.weight E (-3) := by
  obtain ⟨C,_,hC⟩ := h.return_bounds
  obtain ⟨d,hd,hi⟩ := h.return_integral
  have hs (i : E.Idx E) : ∀ᶠ b in (l:Filter α), -3 < E.degree E i → E.entry E i (F.R (e b)) = 0 := by
    by_cases he : -3 < E.degree E i
    · have hp := two_powers (y_large h.left) hr (show -E.degree E i + (-2) ≤ 0 by omega) (Or.inr (by norm_num)) C
      simp only [neg_neg,zpow_ofNat,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] at hp
      have hv := decay_of_sq (hC.mono fun _ hb => hb i) hp
      exact (E.constant_of_tendsto E hd hi i hv).mono fun _ hb _ => hb
    exact Eventually.of_forall fun _ hb => (he hb).elim
  exact (eventually_all.mpr hs).mono fun _ hb => (E.weight_iff E _ _).mpr hb

theorem Match.comparable_weight {c : ℝ} (hc : 0 < c) (hr : Tendsto (fun b => y (t b) / y (s b)) (l:Filter α) (𝓝 c)) :
    (∀ᶠ b in (l:Filter α), (e b).l ∈ E.weight F 0) ∧
    ∀ i : E.Idx F, E.degree F i = 0 → ∃ C : ℝ, ∀ᶠ b in (l:Filter α), ‖E.entry F i (e b).l‖ ≤ C := by
  obtain ⟨C,_,hC⟩ := h.entry_bounds
  have hi : ∀ᶠ b in (l:Filter α), FixedSpan.Integral ((1:ℂ) • (e b).l) :=
    h.integral.mono fun _ hb => by rw [one_smul]; exact hb.1
  have ht (i : E.Idx F) (he : 0 ≤ E.degree F i) :=
    two_powers (y_large h.left) hr (show E.D.grade i.2 + (-F.D.grade i.1) ≤ 0 from by unfold degree at he; omega)
      (Or.inl hc.ne') C
  constructor
  · have hs (i : E.Idx F) : ∀ᶠ b in (l:Filter α), 0 < E.degree F i → E.entry F i (e b).l = 0 := by
      by_cases he : 0 < E.degree F i
      · have hp := ht i he.le
        rw [if_neg (by unfold degree at he; omega),mul_zero,zero_mul] at hp
        have hv := decay_of_sq (hC.mono fun _ hb => hb.1 i) hp
        exact (E.constant_of_tendsto F one_ne_zero hi i hv).mono fun _ hb _ => hb
      exact Eventually.of_forall fun _ hb => (he hb).elim
    exact (eventually_all.mpr hs).mono fun _ hb => (E.weight_iff F _ _).mpr hb
  intro i he
  have hp := ht i he.ge
  rw [if_pos (by unfold degree at he; omega),mul_one,neg_neg] at hp
  let M := C * c^(F.D.grade i.1)
  refine ⟨M+2,?_⟩
  filter_upwards [hC,hp.eventually (eventually_le_nhds (lt_add_one M))] with b hb hm
  have hg := (hb.1 i).trans hm
  nlinarith only [hg,sq_nonneg (‖E.entry F i (e b).l‖ - 1/2)]

end ZilberPink.Coordinates.SplitLimit.GradedEnd
