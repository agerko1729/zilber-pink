import ZilberPink.EnergyPathWalk
import ZilberPink.YGAvoiding

/-!
# Metric disks along a short walk

At each center take a fixed fraction of the distance
to the punctures. The fraction allows for a prescribed
multiplier in the gradient estimate.
-/

namespace ZilberPink.Energy.Cut.ShortWalk

open Set MeasureTheory Metric

variable {Ω : Type*} [TopologicalSpace Ω] {z : Ω → ℂ} {P : Finset ℂ}
    {R ε C K : ℝ} {p q : Ω} {ρ : ℂ → ℝ}

theorem exists_disks (h : ShortWalk z P R ε p q C) (hz : Continuous z)
    (hn : P.Nonempty) (hr : ∀ v ∈ P, ‖v‖ ≤ R) (he : 0 < ε)
    (hK : 0 ≤ K) (hb : ∀ w ∉ P, 0 ≤ ρ w ∧ ρ w * infDist w P ≤ K) :
    ∃ (l : ℝ) (γ : ℝ → Ω) (D : PathDisks 0 l),
      γ 0 = p ∧ γ l = q ∧ ContinuousOn γ (Icc 0 l) ∧
      (∀ a ∈ Icc 0 l, z (γ a) = (D.D a).center) ∧
      (∀ a ∈ Icc 0 l, (D.D a).region ⊆ core P R ε) ∧
      (∀ a ∈ Icc 0 l, ∀ w ∈ (D.D a).region, ρ w * (D.D a).radius ≤ Real.log 2 / 8) ∧
      D.cost l ≤ 100 * (K+1) * C := by
  let δ := (100 * (K+1))⁻¹
  have hd : 0 < δ := by unfold δ; positivity
  have hδ : δ * (100 * (K+1)) = 1 := inv_mul_cancel₀ (by positivity)
  have hu : δ ≤ 1/2 := by nlinarith [mul_nonneg hd.le hK]
  have hc : 2*δ*K ≤ Real.log 2 / 8 := by
    have hl := Real.one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)
    linarith
  obtain ⟨l,γ,hl,h₀,h₁,hγ,hbound,hw,hI⟩ := h
  have hs (u v) (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ l) :
      dist (z (γ v)) (z (γ u)) ≤ ∫ _ in u..v, (1:ℝ) := by simpa using hw u v hu huv hv
  obtain ⟨D,hD,hcore,hsmall,hcost⟩ := PathDisks.exists_small_avoiding hd hu hc hb hn hr he hbound hl
    (hz.comp_continuousOn hγ) intervalIntegrable_const (fun _ _ => zero_le_one) hs
  refine ⟨l,γ,D,h₀,h₁,hγ,fun a _ => (hD a).symm,hcore,hsmall,?_⟩
  rw [hcost]
  simp only [δ,inv_inv,one_div]
  exact mul_le_mul_of_nonneg_left hI (by positivity)

end ZilberPink.Energy.Cut.ShortWalk
