import ZilberPink.ClusterCovers

/-!
# Strict mass estimates without height bounds on extra constants

The number of projected conjugates and the
degree of the return can both grow. The
normalized mass controls the height with a
uniform power saving at the chosen depth.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster

open Polynomial
noncomputable section
open scoped NumberField

open Separation Filter Coordinates
open scoped Topology

variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ C : ℝ} {x : ℕ → Vec 1}

theorem uniform_data (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hi : IndependentResidue L u g x) (hk : g < κ)
    (hx : ∀ᶠ a in (L : Filter ℕ), ‖x a 0‖ ≤ C) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ᶠ a in (L : Filter ℕ), ∃ (m : ℕ) (D : ℝ),
      0 < D ∧ Data m (x a 0) (fineRadius u κ a) (Real.exp D) ∧
      ∀ (E : CoeffField) (h : ℕ), (Module.finrank ℚ E:ℝ) ≤ fineScale u δ a →
        ((m+2:ℕ):ℝ)*(1+h) ≤ 2*((m+2:ℕ)+17*D) →
          (Module.finrank ℚ E:ℝ)*(m+2:ℕ)*(h+(u a:ℝ)^ε) ≤ (fineScale u κ a)^(1-ε) := by
  obtain ⟨e,_,he,h⟩ := exists_data hu hm hi hk hx
  let δ := (κ-e)/2
  have hδ : 0 < δ := by unfold δ; linarith
  have he' : δ+e < κ := by unfold δ; linarith
  obtain ⟨v,hv,hv'⟩ := exists_between he'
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
    ht.eventually (scale_loss 2 hv)] with a h ha hcost
  obtain ⟨m,D,hD,hs,ht⟩ := h
  refine ⟨m,D,hD,ht,?_⟩
  intro E h hr hH'
  let d := m+2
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
  exact hbnd

theorem exists_returns (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hi : IndependentResidue L u g x) (hk : g < κ)
    (hx : ∀ᶠ a in (L : Filter ℕ), ‖x a 0‖ ≤ C) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ᶠ a in (L : Filter ℕ), ∃ m : ℕ, ∀ T : Plane.Datum,
      (Module.finrank ℚ T.E:ℝ) ≤ fineScale u δ a → ∀ᶠ N : ℕ in atTop, ∃ S : Finset ℂ,
        ConjugateSet T.E m N S ∧ ∀ z ∈ S, ‖z-x a 0‖ < fineRadius u κ a ∧
          ∃ h : ℕ, Locus.ArithmeticCost (fun _ : Fin 1 => z) (Module.finrank ℚ T.E*(m*N)) h ∧
            (Module.finrank ℚ T.E:ℝ)*m*(h+(u a:ℝ)^ε) ≤ (fineScale u κ a)^(1-ε) ∧
            ∀ p, Cover T p → Packets T.E z S (h+(u a:ℝ)^ε) ((fineScale u κ a)^(1-ε)) p := by
  obtain ⟨ε,δ,hε,hδ,h⟩ := uniform_data hu hm hi hk hx
  refine ⟨ε,δ,hε,hδ,?_⟩
  filter_upwards [h] with a h
  obtain ⟨m,D,hD,hdata,hb⟩ := h
  refine ⟨m+2, fun T hT => ?_⟩
  filter_upwards [hdata.exists_cluster T] with N hN
  obtain ⟨S,hS,hr⟩ := hN
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hS.pos
  have hd : 2 ≤ (m+2)*N := (show 2 ≤ m+2 by omega).trans (Nat.le_mul_of_pos_right _ hS.pos)
  refine ⟨S,hS,fun z hz => ?_⟩
  obtain ⟨ht,hs⟩ := hr z hz
  obtain ⟨b,hc,hb'⟩ := hs.cost T.gaussian T.prime T.mem hd (by positivity)
  have hH : ((m+2:ℕ):ℝ)*(1+b) ≤ 2*((m+2:ℕ)+17*D) := by
    apply (mul_le_mul_iff_right₀ hn).mp
    rw [Nat.cast_mul] at hb'
    linarith only [hb']
  have hK := hb T.E b hT hH
  exact ⟨ht,b,hc,hK,fun _ hp => hS.cover hz hs hd (by positivity) hK hp⟩

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster
