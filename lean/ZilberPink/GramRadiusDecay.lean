import ZilberPink.GramRadiusGate
import ZilberPink.GramRadiusScale

namespace ZilberPink.GramRadius

open Set Function Filter
open scoped Topology
noncomputable section

open Energy Energy.Hermitian GramField GramLeak MeasureTheory RiemannCover PathCover CauchyGate
variable {P : Finset ℂ} {w : punctured P} {D₀ : Disk}

/-- On the fixed based punctured plane, the cover, frame,
density and number of modes may all vary with the index. -/
theorem gate_decay (hD : D₀.region ⊆ punctured P) (hw : D₀.center = w.val)
    {α : Type} (f : Filter α) (n r d l j : α → ℕ) (M : ∀ i, Model P (n i)) [∀ i, ConnectedSpace (M i).Ω]
    (G : α → Type) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (D : ∀ i, ArithmeticFrame.Deck (M i) (G i)) (h : ∀ i, (M i).IsArithmetic)
    (A : ∀ i, ArithmeticFrame.Frame (D i) (h i)) (ρ : ∀ i, G i →* Equiv.Perm (Fin (r i)))
    (H : ∀ i, FlatMetric (flat (D i)) (rep (ρ i))) (x : ∀ i, (M i).layer w)
    (X : ∀ i, Frame (Fin (r i))) (s t : ∀ i, List (Step (M i) (Fin (r i)))) (a c : α → ℝ)
    (hs : ∀ᶠ i in f, 0 ≤ a i ∧ 0 ≤ c i ∧ 0 < r i ∧ 0 < d i ∧ IntegrableOn (H i).baseDensity (flat (D i)).base ∧
      (H i).value (x i).val = metric (X i) ∧ Control (H i) D₀ (j i) (c i) ∧
      (∀ b ∈ s i, b.ideal ∈ range (ρ i)) ∧ (∀ b ∈ t i, b.ideal ∈ range (ρ i)))
    (hp : Tendsto (fun i => a i*Real.log (2*(1+(M i).S.degree))) f (𝓝 0))
    (he : Tendsto (fun i => (a i*(M i).S.degree)^2*((j i+1)*(H i).total (flat (D i)).base/r i)) f (𝓝 0))
    (hc : Tendsto (fun i => a i*(M i).S.degree*c i/r i) f (𝓝 0)) :
    let U := fun i => gate (product (A i) (ρ i) (d i) (l i) (s i)) (product (A i) (ρ i) (d i) (l i) (t i))
    let Z := fun i => double (copies (d i) (X i))
    Tendsto (fun i => a i*logVol (U i)/(2*(d i:ℝ)*r i)) f (𝓝 0) →
      Tendsto (fun i => a i*leak (U i) (Z i) (Z i)/(2*(d i:ℝ)*r i)) f (𝓝 0) ∧
      Tendsto (fun i => a i*leak (U i)⁻¹ (Z i) (Z i)/(2*(d i:ℝ)*r i)) f (𝓝 0) := by
  intro U Z hU
  obtain ⟨L,hL,hb⟩ := gate_bound hD hw
  have hv := hU.add (normalized_limit hp he hc L)
  rw [add_zero] at hv
  have ht : Tendsto (fun i => a i*leak (U i) (Z i) (Z i)/(2*(d i:ℝ)*r i)) f (𝓝 0) := by
    refine squeeze_zero' (hs.mono fun i hi => div_nonneg (mul_nonneg hi.1 (leak_nonneg ..)) (by positivity)) ?_ hv
    filter_upwards [hs] with i hi
    obtain ⟨ha,hc,hr,hd,hI,hX,he,hs',ht⟩ := hi
    have hn : 0 < 2*(d i:ℝ)*r i := by positivity
    have hq := (hb _ (M i) (G i) (D i) (h i) (A i) _ (ρ i) (H i) hI (x i) (X i) hX
      (j i) (c i) hc he (s i) (t i) hs' ht (d i) (l i)).2
    let E := (H i).total (flat (D i)).base
    let v := cost (M i).S.degree (j i) (r i) L E (c i)
    have h₀ : leak (U i) (Z i) (Z i) ≤ logVol (U i) + 2*d i*v := sub_le_iff_le_add'.mp (abs_le.mp hq).2
    calc
      _ ≤ a i*(logVol (U i) + 2*d i*v)/(2*(d i:ℝ)*r i) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₀ ha) hn.le
      _ = a i*logVol (U i)/(2*(d i:ℝ)*r i) + a i*v/r i := by
        field_simp
      _ ≤ _ := add_le_add_right (cost_le_normalized ha hL _ _ hr E (c i)) _
  refine ⟨ht,ht.congr' (.of_forall fun i => ?_)⟩
  change _ = a i * leak (U i)⁻¹ (Z i) (Z i) / _
  rw [leak_inv _ _ (det_gate ..)]

end
end ZilberPink.GramRadius
