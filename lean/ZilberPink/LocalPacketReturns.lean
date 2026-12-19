import ZilberPink.LocalPacketStrict

/-!
# Simultaneous returns over varying number fields

No coprimality condition on the cover degree is
imposed. The prime is selected before the point
and the point before the covers.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket

open Polynomial
noncomputable section
open scoped NumberField

open Separation
open Filter Coordinates
open scoped Topology

variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ C : ℝ} {x : ℕ → Vec 1}

theorem exists_simultaneous_returns (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hi : IndependentResidue L u g x) (hk : g < κ)
    (hx : ∀ᶠ a in (L : Filter ℕ), ‖x a 0‖ ≤ C) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ᶠ a in (L : Filter ℕ), ∀ (E : CoeffField) [NumberField E],
      Gaussian.field ≤ E → (Module.finrank ℚ E:ℝ) ≤ fineScale u δ a → Generated E (fineScale u δ a) →
        ∀ (P : Ideal (𝓞 E)), P.IsPrime → ∀ k : ℕ, 0 < k → (k:ℝ) ≤ Real.exp (fineScale u δ a) →
          (k:𝓞 E) ∈ P → ∃ (z : ℂ) (m h : ℕ) (H : ℝ), 2 ≤ m ∧ Source P k m z H ∧
            ‖x a 0-z‖ < fineRadius u κ a ∧ Locus.ArithmeticCost (fun _ : Fin 1 => z) (Module.finrank ℚ E*m) h ∧
            (Module.finrank ℚ E:ℝ)*m*(h+(u a:ℝ)^ε) ≤ (fineScale u κ a)^(1-ε) ∧
            ∀ p, Ramified P p → PacketBound E z (h+(u a:ℝ)^ε) ((fineScale u κ a)^(1-ε)) (view (embed p)-Polynomial.C z) := by
  obtain ⟨b,e,δ,hb,hδ,hbe,he,h⟩ := exists_strict_eisenstein hu hm hi hk hx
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
  refine ⟨ε,δ,hε,hδ,?_⟩
  filter_upwards [h,ht.eventually (eventually_ge_atTop 1),
    ht.eventually (scale_loss 2 hv)] with a h ha hcost E hE hG hr hgen P hP k hk hk' hmemp
  let B := fineScale u b a
  have hB : 1 ≤ B := Real.one_le_rpow ha hb.le
  let m := ⌈2*B⌉₊
  have hm : (m:ℝ) ≤ 10*B := by linarith [Nat.ceil_lt_add_one (show 0 ≤ 2*B by positivity)]
  obtain ⟨z,H,hH,hs,hS,hr'⟩ := h m (Nat.le_ceil _) hm E hG hr hgen P hP k hk hk' hmemp
  let d := m+2
  have hd : 2 ≤ d := by omega
  obtain ⟨h,hJ,hH'⟩ := hS.cost hG hP hmemp hd hH
  have he : ((Module.finrank ℚ E : ℝ)*d) * (1+h) ≤ (u a:ℝ)^v := calc
    _ ≤ fineScale u δ a * (2*fineScale u e a) := by
      rw [mul_assoc]
      exact mul_le_mul hr (hH'.trans (mul_le_mul_of_nonneg_left hs (by positivity)))
        (by positivity) (by unfold fineScale; positivity)
    _ = 2*(u a:ℝ)^(δ+e) := by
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
  exact ⟨z,d,h,H,hd,hS,hr',hJ,hbnd,fun _ hp => hS.packet hG hP hmemp hd (by positivity) hbnd hp⟩

end
end ZilberPink.Precision.LineApprox.LocalPacket
