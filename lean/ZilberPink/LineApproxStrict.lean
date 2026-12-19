import ZilberPink.LineApproxFinite
import ZilberPink.LineApproxScale
import ZilberPink.LineApproxTest

/-!
# A strict saving for fine approximation in one variable

The polynomial degree plus the logarithm of the
Mahler measure costs a strictly smaller power than
the scale determining the radius of the disk.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

open Filter Coordinates
open scoped Topology

variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec 1}

theorem exists_strict_root (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hi : IndependentResidue L u g x) (hk : g < κ) :
    ∃ e : ℝ, 0 < e ∧ e < κ ∧ ∀ᶠ a in (L : Filter ℕ), ∃ (f : Polynomial ℤ) (z : ℂ),
      Irreducible f ∧ f.natDegree ≠ 0 ∧ size f ≤ fineScale u e a ∧
        (poly f).eval z = 0 ∧ ‖x a 0-z‖ < fineRadius u κ a := by
  obtain ⟨r,hr,hr'⟩ := exists_between hk
  have h₀ := hu.1.trans_lt hr
  obtain ⟨m,hm',hh⟩ := exists_threshold hu hm hi hr
  obtain ⟨b,s,hb,hb',hs,h⟩ := exists_exponents h₀ hr' hm'
  obtain ⟨e,he,he'⟩ := exists_between hb'
  have hv : Tendsto (fun a => (u a:ℝ)) (L : Filter ℕ) atTop := tendsto_natCast_atTop_atTop.comp hu.2
  refine ⟨e,(h₀.trans hb).trans he,he',?_⟩
  filter_upwards [hv.eventually (eventually_ge_atTop 1),hv.eventually h,hv.eventually (scale_loss 1111 he),
    hm 0 b (hr.trans hb),hh] with a ha h he ht hh
  let v := (u a:ℝ)
  let i := ⌈2*v^s⌉₊
  have hp : 1 ≤ v^κ := Real.one_le_rpow ha (hu.1.trans_lt hk).le
  have hL := mul_nonneg (zero_le_one.trans hp) (Real.log_nonneg hp)
  have hH := Real.one_le_rpow ha hs.le
  have hB := Real.one_le_rpow ha (h₀.trans hb).le
  have h₁ : 0 < i := Nat.ceil_pos.mpr (by positivity)
  have h₂ : i^m ≤ u a := Nat.cast_le.mp (show ((i^m:ℕ):ℝ) ≤ u a by rw [Nat.cast_pow]; exact h.2.2)
  have htest (f : Polynomial ℤ) (hf : f ≠ 0) (hs : size f ≤ v^s) :
      Real.exp (-(v^b)) ≤ ‖(poly f).eval (x a 0)‖ := by
    have hc : 2*size f ≤ i := (mul_le_mul_of_nonneg_left hs (by norm_num)).trans (Nat.le_ceil _)
    exact (Real.exp_le_exp.mpr (neg_le_neg (Real.rpow_le_rpow_of_exponent_le ha hb.le))).trans
      (hh i h₁ h₂ f hf hc).le
  obtain ⟨f,z,hf,hd,hs,hz,hz'⟩ :=
    exists_root_of_tests hL (zero_le_one.trans hH) hB h.1 h.2.1 ht htest
  exact ⟨f,z,hf,hd,hs.trans he,hz,by simpa only [fineRadius,fineScale,neg_mul] using hz'⟩

end
end ZilberPink.Precision.LineApprox
