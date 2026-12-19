import ZilberPink.ConstantPacketMass
import ZilberPink.ConstantPacketDegree
import ZilberPink.KummerStrict

/-!
# Fine returns with varying coefficient fields

No bound on the heights of the extra constants is
needed here. The cover degree must be coprime to
the index of their pointwise stabilizer.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

open Filter Coordinates
open scoped Topology

variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ C : ℝ} {x : ℕ → Vec 1}

theorem exists_simultaneous_returns_over (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hi : IndependentResidue L u g x) (hk : g < κ)
    (hx : ∀ᶠ a in (L : Filter ℕ), ‖x a 0‖ ≤ C) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ᶠ a in (L : Filter ℕ), ∀ (E : Separation.CoeffField) [NumberField E],
      (Module.finrank ℚ E : ℝ) ≤ fineScale u δ a → ∃ (z : ℂ) (d h : ℕ),
      ‖x a 0-z‖ < fineRadius u κ a ∧ Locus.ArithmeticCost (fun _ : Fin 1 => z) d h ∧
        ((Module.finrank ℚ E : ℝ)*d) * (h+(u a:ℝ)^ε) ≤ (fineScale u κ a)^(1-ε) ∧
        SimultaneousOver E z (h+(u a:ℝ)^ε) ((fineScale u κ a)^(1-ε)) := by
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
  let δ := min b ((v-e)/2)
  have hδ : 0 < δ := lt_min hb (by linarith)
  have hvv : δ+e < v := by dsimp [δ]; linarith [min_le_right b ((v-e)/2)]
  refine ⟨ε,δ,hε,hδ,?_⟩
  filter_upwards [h,ht.eventually (eventually_ge_atTop 1),
    ht.eventually (scale_loss (2*Module.finrank ℚ Gaussian.field) hvv)] with a h ha hcost E hE hr
  let B := fineScale u b a
  have hB : 1 ≤ B := Real.one_le_rpow ha hb.le
  obtain ⟨m,hm,hm',hcm⟩ := exists_degree E hB
    (hr.trans (Real.rpow_le_rpow_of_exponent_le ha (min_le_left _ _)))
  obtain ⟨q,z,hq,hn,hs,hz,hr'⟩ := h m hm hm'
  have hd : (perturbed (m+2) q).natDegree ≠ 0 := by rw [perturbed_degree hq]; omega
  obtain ⟨d,h,hJ,hH⟩ := arithmeticCost_root (m:=1) (irreducible_perturbed hq) hd hz
  have he : ((Module.finrank ℚ E : ℝ)*d) * (1+h) ≤ (u a:ℝ)^v := calc
    _ ≤ fineScale u δ a * (2*(Module.finrank ℚ Gaussian.field:ℝ)*fineScale u e a) := by
      rw [mul_assoc]
      exact mul_le_mul hr (hH.trans (mul_le_mul_of_nonneg_left hs (by positivity)))
        (by positivity) (by unfold fineScale; positivity)
    _ = 2*(Module.finrank ℚ Gaussian.field:ℝ)*(u a:ℝ)^(δ+e) := by
      unfold fineScale
      rw [Real.rpow_add (zero_lt_one.trans_le ha)]
      ring
    _ ≤ _ := hcost
  have hbnd : ((Module.finrank ℚ E : ℝ)*d) * (h+(u a:ℝ)^ε) ≤ (fineScale u κ a)^(1-ε) := calc
    _ ≤ ((Module.finrank ℚ E : ℝ)*d)*(1+h)*(u a:ℝ)^ε := by
      rw [mul_assoc ((Module.finrank ℚ E : ℝ)*d)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have hh := mul_le_mul_of_nonneg_left (Real.one_le_rpow ha hε.le) (Nat.cast_nonneg (α:=ℝ) h)
      linarith only [hh]
    _ ≤ (u a:ℝ)^v*(u a:ℝ)^ε := mul_le_mul_of_nonneg_right he (by positivity)
    _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans_le ha),heq,Real.rpow_mul (Nat.cast_nonneg _)]; rfl
  exact ⟨z,d,h,hr',hJ,hbnd,simultaneousOver_of_perturbed hq hn hz E hcm hJ (by positivity) hbnd⟩

end
end ZilberPink.Precision.LineApprox
