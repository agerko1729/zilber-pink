import ZilberPink.AuxiliaryJetTransfer
import ZilberPink.ABRAuxiliary
import ZilberPink.HorizontalJetTest

/-!
# Two auxiliary tests for a drop in orbit rank

At one fixed degree and order it suffices to test the
codimensions on an auxiliary chart. The full measured
bands instead imply the linear bound at every fixed
degree and order, without a small-section assumption.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}


namespace Representative

variable {D} (P : D.Representative I u g y z)
    (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))


variable (hs : M.Smooth)

include hM hu hy hs in
theorem dropJetTest_of_auxiliary {R : Jets.Rows n r} (hR : P.ValidRows R) (l k : ℕ) (hk : 0 < k)
    (h : ∀ᶠ a in (I : Filter ℕ), V.pointOrbitRank (y a) < V.data.a (P.B.Y a) →
      V.data.g (P.B.Y a) = 0 ∨ ∃ b : Jets.Probe P.N.s P.N.p R, P.Auxiliary a b ∧
        Jets.weight (Jets.pullback (P.jetGroup a) l b.φ) k + k ^ V.data.g (P.B.Y a) <
          k * Module.finrank ℂ (Jets.groupPolynomials (P.jetGroup a) l)) :
    D.HasDropJetTest I u g y := by
  refine ⟨z,P,?_⟩
  filter_upwards [h,P.weight_le_auxiliary hM hu hy hs hR l k] with a h he hd
  rcases h hd with h | ⟨b,hb,h⟩
  · exact Or.inl h
  exact Or.inr ⟨l,k,hk,(Nat.add_le_add_right (he b hb) _).trans_lt h⟩

include hM hu hy hs in
theorem jetBounds_of_measuredTests (hm : P.HasMeasurements) : D.HasJetBounds I u g y := by
  obtain ⟨R,hR,hm⟩ := hm
  obtain ⟨K,hK,hT⟩ := V.near_gauge_bound hs D.mem
  obtain ⟨C,η,hC,hC',hη,h⟩ := hm _ hT K
  apply P.jetBounds_of_auxiliary hM hu hy hs hR
  refine ⟨4*C/η,fun l s hl hs' => ?_⟩
  filter_upwards [h l s hl hs',P.jetGroup_dimension hs hM hu hy] with a ha hG
  obtain ⟨hG,_⟩ := hG
  obtain ⟨p,hp,⟨hi,hg⟩,k,B,e,hk,hB,he,hm⟩ := ha
  refine ⟨p,hp,hm.linearBound (V.polarized _ _ hi).basis (hK.trans_le hk) hη hC' hB ?_⟩
  exact (hg k C hk hC _ hG.one_mem l e he).1

include hM hu hy hs in
theorem dropJetTest_of_measuredTests (hm : P.HasMeasurements) : D.HasDropJetTest I u g y :=
  (P.jetBounds_of_measuredTests hM hu hy hs hm).dropJetTest hs hM hu hy

end Representative
end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
