import ZilberPink.KummerPackets
import ZilberPink.KummerStrict

/-!
# Fine returns with simultaneous conjugates on polynomial covers

The point and exponent are chosen before the
cover. We treat a bounded independent complex
coordinate, Gaussian constants and monic integral
polynomials totally ramified modulo two at zero.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

open Filter Coordinates
open scoped Topology

variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ C : ℝ} {x : ℕ → Vec 1}

theorem exists_simultaneous_returns (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hi : IndependentResidue L u g x) (hk : g < κ)
    (hx : ∀ᶠ a in (L : Filter ℕ), ‖x a 0‖ ≤ C) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ a in (L : Filter ℕ), ∃ (z : ℂ) (d h : ℕ),
      ‖x a 0-z‖ < fineRadius u κ a ∧ Locus.ArithmeticCost (fun _ : Fin 1 => z) d h ∧
        (d:ℝ) * (h+(u a:ℝ)^ε) ≤ (fineScale u κ a)^(1-ε) ∧
        Simultaneous z (h+(u a:ℝ)^ε) ((fineScale u κ a)^(1-ε)) := by
  obtain ⟨b,e,hb,hbe,he,h⟩ := exists_strict_eisenstein hu hm hi hk hx
  obtain ⟨v,hv,hv'⟩ := exists_between he
  let ε := (κ-v)/(1+κ)
  have hκ := hu.1.trans_lt hk
  have hε : 0 < ε := div_pos (sub_pos.mpr hv') (by linarith)
  have heq : v + ε = κ*(1-ε) := by
    have hne : 1+κ ≠ 0 := by linarith
    dsimp [ε]
    field_simp
    ring
  have ht : Tendsto (fun a => (u a:ℝ)) (L : Filter ℕ) atTop := tendsto_natCast_atTop_atTop.comp hu.2
  refine ⟨ε,hε,?_⟩
  filter_upwards [h,ht.eventually (eventually_ge_atTop 1),
    ht.eventually (scale_loss (2*Module.finrank ℚ Gaussian.field) hv)] with a h ha hcost
  let B := fineScale u b a
  have hB : 1 ≤ B := Real.one_le_rpow ha hb.le
  let m := ⌈2*B⌉₊
  have hm : (m:ℝ) ≤ 10*B := by linarith [Nat.ceil_lt_add_one (show 0 ≤ 2*B by positivity)]
  obtain ⟨q,z,hq,hn,hs,hz,hr⟩ := h m (Nat.le_ceil _) hm
  have hd : (perturbed (m+2) q).natDegree ≠ 0 := by rw [perturbed_degree hq]; omega
  obtain ⟨d,h,hJ,hH⟩ := arithmeticCost_root (m:=1) (irreducible_perturbed hq) hd hz
  have he : (d:ℝ) * (1+h) ≤ (u a:ℝ)^v :=
    hH.trans ((mul_le_mul_of_nonneg_left hs (by positivity)).trans hcost)
  have hbnd : (d:ℝ) * (h+(u a:ℝ)^ε) ≤ (fineScale u κ a)^(1-ε) := calc
    _ ≤ (d:ℝ)*(1+h)*(u a:ℝ)^ε := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      have hh := mul_le_mul_of_nonneg_left (Real.one_le_rpow ha hε.le) (Nat.cast_nonneg (α:=ℝ) h)
      linarith only [hh]
    _ ≤ (u a:ℝ)^v*(u a:ℝ)^ε := mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans_le ha),heq,Real.rpow_mul (Nat.cast_nonneg _)]; rfl
  exact ⟨z,d,h,hr,hJ,hbnd,simultaneous_of_perturbed hq hn hz hJ (by positivity) hbnd⟩

end
end ZilberPink.Precision.LineApprox
