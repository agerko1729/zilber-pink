import ZilberPink.ABRGrowth
import ZilberPink.ABMDiagonal

/-!
# Linear dependence on degree at bounded logarithmic depth

The choice of exponent precedes that of the degree,
the locus and the sample.
-/

namespace ZilberPink.Coordinates.Variation

open Set Jets Tensor
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {x : X}
    {K : Type*} [TopologicalSpace K] [CompactSpace K] {k : ℕ} (S : HolomorphicSector M x K k)

include hs

theorem sector_gauge (m : ℕ) :
    ∃ L D : ℕ, 1 ≤ L ∧ ∀ (u : ℝ), L ≤ u → ∀ (p : K) (z : Vec k), (∀ i, 1 ≤ (z i).im) →
      1+‖z‖ ≤ u^m → ∀ y (γ : Path (M.point y) (M.point x)), S.lift (p,z) = ⟨M.point y,.mk γ.symm⟩ →
      ∀ (G : Set (Mat r)) (hG : 1 ∈ G) (d : ℕ) (e : PolynomialGauge G d),
        QuotientGauge V.weight V.label (V.Q x) (V.transportedFrame γ).val e →
          BoundedGauge e hG (u^((D:ℝ)*(d:ℝ))) := by
  obtain ⟨A,N,hA,hW⟩ := V.sector_diagonal hs S
  obtain ⟨C,hC,h⟩ := gauge_growth (V.Q x)
  obtain ⟨L,hL⟩ := exists_nat_ge (max C (A:ℝ))
  have hL' : 1 ≤ (L:ℝ) := hC.trans ((le_max_left _ _).trans hL)
  refine ⟨L,1+(1+m*N)*5,by exact_mod_cast hL',fun u hu p z hz hm y γ hγ G hG d e he => ?_⟩
  have h₁ := hL'.trans hu
  have h₀ : 0 ≤ u := zero_le_one.trans h₁
  have ha : (A:ℝ) ≤ u := (le_max_right _ _).trans (hL.trans hu)
  have hc : C ≤ u := (le_max_left _ _).trans (hL.trans hu)
  have hb : (A:ℝ)*(1+‖z‖)^N ≤ u^(1+m*N) := by
    rw [pow_add,pow_one,pow_mul]
    exact mul_le_mul ha (pow_le_pow_left₀ (by positivity) hm _) (by positivity) h₀
  apply (h _ _ _ (V.polarized_transportedFrame γ) _ (one_le_pow₀ h₁)
    (fun i => (hW p z hz y γ hγ i).trans hb) G hG d e he).mono
  rw [← Nat.cast_mul,Real.rpow_natCast,pow_mul,pow_add u 1 ((1+m*N)*5),pow_one,pow_mul u (1+m*N) 5]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right hc (by positivity)) _

end
end ZilberPink.Coordinates.Variation
