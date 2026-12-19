import ZilberPink.DiskMomentsSupport
import ZilberPink.DiskMomentsCutoff

/-!
# Positive moments localized in any principal open

The auxiliary polynomial absorbs the loss where the cutoff is removed.
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction
noncomputable section

open Filter Metric
open scoped Topology

variable {n : ℕ} {H A R r : ℝ} {t : Vec n}

theorem localize (hr : Real.exp (-H) < r) (hR : 0 ≤ R)
    (h : ∀ j : ℕ, 0 < j → ∀ f : Vec n → ℝ, (∀ z, 0 ≤ f z) →
      (∀ z ∈ box t (Real.exp (-H)), f z = 1) →
      ∀ p : ZPoly n, p.totalDegree ≤ 2*j →
        (∀ z, ‖MvPolynomial.eval z (cast n p)‖ ≤ Real.exp (j*(fs z+2+A-R*f z))) → p = 0)
    {q : ZPoly n} (hq : q ≠ 0) :
    ∃ (C : Cutoff (ball t r ∩ principal q)) (M ρ : ℝ), Positive (sym C.f) M ρ ∧ M+A = 2*R*ρ := by
  classical
  obtain ⟨l,hl,hd,hb⟩ := exists_uniform_bound q hq
  obtain ⟨C,hC⟩ := exists_cutoff (t:=t) q (l*R) (Real.exp_nonneg _) hr
  let f (z : Vec n) := if z ∈ box t (Real.exp (-H)) then (1:ℝ) else 0
  have h₀ (z) : 0 ≤ f z := by unfold f; split_ifs <;> positivity
  have h₁ (z) (hz : z ∈ box t (Real.exp (-H))) : f z = 1 := if_pos hz
  have hq' (z : Vec n) : ‖MvPolynomial.eval z (cast n q)‖ ≤
      Real.exp (l*(fs z/2+1-R*(f z-2*sym C.f z))) := by
    have hp := (sym_mem C.bound z).1
    rcases le_or_gt (f z) (2*sym C.f z) with hu|hu
    · refine (hb z).trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)))
      linarith [mul_nonpos_of_nonneg_of_nonpos hR (sub_nonpos.mpr hu)]
    have hz : z ∈ box t (Real.exp (-H)) := by
      by_contra! hn
      have he : f z = 0 := if_neg hn
      linarith
    have he : ‖MvPolynomial.eval z (cast n q)‖ ≤ Real.exp (-(l*R)) := by
      by_contra! he
      rw [h₁ z hz,sym,hC z hz he.le] at hu
      linarith [(C.bound (star z)).1]
    refine he.trans (Real.exp_le_exp.mpr ?_)
    rw [h₁ z hz,← mul_neg]
    exact mul_le_mul_of_nonneg_left (by linarith [fs_nonneg z,mul_nonneg hR hp]) (Nat.cast_nonneg _)
  refine ⟨C,exists_positive (sym_mem C.bound) ?_⟩
  rintro ⟨m,p,hm,hp,hd',hb'⟩
  have he := h (l*m) (Nat.mul_pos hl hm) f h₀ h₁ (p^l * q^m)
    ((product_degree hd' hd l m).trans_eq (by ring)) (fun z => by
      refine (product_norm (hb' z) (hq' z) _ _).trans (Real.exp_le_exp.mpr ?_)
      push_cast
      linarith only [mul_nonneg (Nat.cast_nonneg (α:=ℝ) l) (Nat.cast_nonneg (α:=ℝ) m)])
  exact mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hq) he

variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ K : ℝ} {x : ℕ → Vec n}

theorem exists_moments (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hi : IndependentResidue L u g x)
    (hk : g < κ) (hK : κ ≤ K) :
    ∃ ξ : ℝ, 0 < ξ ∧ ξ < 1 ∧ ∀ᶠ a in (L : Filter ℕ), ∀ k : ℝ, (u a:ℝ)^κ ≤ k → k ≤ (u a:ℝ)^K →
      ∀ q : ZPoly n, q ≠ 0 → ∃ (C : Cutoff (ball (x a) (Real.exp (-k*Real.log k)) ∩ principal q))
        (M ρ : ℝ), Positive (sym C.f) M ρ ∧ 0 < ρ ∧ M + (u a:ℝ)^ξ = 2*k^(1-ξ)*ρ := by
  obtain ⟨ξ,hξ,hξ',h⟩ := no_small_section hu hm hi hk hK
  refine ⟨ξ,hξ,hξ',?_⟩
  have hv := tendsto_fineScale hu.2 (hu.1.trans_lt hk)
  filter_upwards [h,hv.eventually (eventually_gt_atTop 1),hu.2.eventually (eventually_gt_atTop 0)]
    with a h hp ha k hk₁ hk₂ q hq
  have h₁ := hp.trans_le hk₁
  have h₂ : 0 < k := by linarith
  have hr : Real.exp (-(2*k*Real.log k)) < Real.exp (-k*Real.log k) :=
    Real.exp_lt_exp.mpr (by linarith [mul_pos h₂ (Real.log_pos h₁)])
  obtain ⟨C,M,ρ,he,hh⟩ := localize hr (Real.rpow_nonneg h₂.le _) (h k hk₁ hk₂) hq
  refine ⟨C,M,ρ,he,?_,hh⟩
  have hv' : 0 < (u a:ℝ)^ξ := by positivity
  exact pos_of_mul_pos_right (hh ▸ add_pos_of_nonneg_of_pos he.1 hv') (by positivity)

end
end ZilberPink.Precision.DiskMoments
