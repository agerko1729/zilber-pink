import ZilberPink.ABRInterior
import ZilberPink.ABRSize
import ZilberPink.ABIAuxiliary

/-!
# Auxiliary measurement test for the interior jet bound

One comparison is needed per fixed degree and order.
The size constants and positive lower bound on active
length must be chosen before both.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative

open Filter Jets Set
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} {D : V.ArithmeticPatch L}
    {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}
    (P : D.Representative I u g y z)

local notation "b" => L.g ∘ L.q ∘ FrameTuple.base n r

/-- Existential test on the same prime. Only the base
coordinates of the auxiliary centers have to be close. -/
def MeasuredTest (R : Jets.Rows n r) (T : X → Prop) (K C η : ℝ) (l s a : ℕ) : Prop :=
  ∃ h : Jets.Probe P.N.s P.N.p R, P.Auxiliary a h ∧ T (b h.center) ∧
    ∃ (k : ℝ) (B : PolynomialBasis (P.jetGroup a) l) (e : PolynomialGauge (P.jetGroup a) l),
      K ≤ k ∧ Submodule.span ℤ (range B) = integralPolynomials (P.jetGroup a) l ∧
      QuotientGauge V.weight V.label (V.Q D.i) (V.H D.i (b h.center)) e ∧
      HasMeasuredBands (P.jetGroup a) V.label (V.H D.i (b h.center)) h.φ l s B e k C η

def HasMeasurements : Prop :=
  ∃ R : Jets.Rows n r, P.ValidRows R ∧ ∀ T : X → Prop, M.Near x T →
    ∀ K : ℝ, ∃ C η : ℝ, 1 ≤ C ∧ (Jets.radius V.label:ℝ) ≤ C ∧ 0 < η ∧
      ∀ l s : ℕ, 0 < l → 0 < s → ∀ᶠ a in (I : Filter ℕ), P.MeasuredTest R T K C η l s a

theorem jetBounds_of_measurements (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))
    (hc : P.Contained) (hm : P.HasMeasurements) : D.HasJetBounds I u g y := by
  obtain ⟨R,hR,hm⟩ := hm
  obtain ⟨K,hK,hT⟩ := V.near_gauge_bound hs D.mem
  obtain ⟨C,η,hC,hC',hη,h⟩ := hm _ hT K
  apply (P.hasJetBounds_iff_auxiliary hs hM hu hy hc hR).mpr
  refine ⟨4*C/η,fun l s hl hs' => ?_⟩
  filter_upwards [h l s hl hs',P.jetGroup_dimension hs hM hu hy] with a ha hG
  obtain ⟨hG,_⟩ := hG
  obtain ⟨p,hp,⟨hi,hg⟩,k,B,e,hk,hB,he,hm⟩ := ha
  refine ⟨p,hp,hm.linearBound (V.polarized _ _ hi).basis (hK.trans_le hk) hη hC' hB ?_⟩
  exact (hg k C hk hC _ hG.one_mem l e he).1

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch.Representative
