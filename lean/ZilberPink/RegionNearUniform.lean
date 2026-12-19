import ZilberPink.RegionDepthAmbient
import ZilberPink.RegionNearBox

/-!
# Uniform strict return disks near prescribed curve points
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic

open Set Function Module Filter RiemannCover Trace GaloisPacket
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)
open LevelReturn Precision Locus Separation Metric SheetReturns DiskMoments DiskMoments.FieldCover RealSampling

local instance : PathConnectedSpace G.planeModel.Ω := M.pathConnected_points



private theorem eventually_slack {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ b : ℕ, (b:ℝ) ≤ (k:ℝ)^(ε/2) →
      ((finrank ℚ Gaussian.field + 3*(b+3)+1 : ℕ):ℝ) ≤ (k:ℝ)^ε := by
  let D := finrank ℚ Gaussian.field
  filter_upwards [eventually_ge_atTop 1,(tendsto_fineScale (u:=id) tendsto_id (half_pos he)).eventually
    (eventually_ge_atTop ((D:ℝ)+14))] with k hk hs b hb
  have hpos : (0:ℝ) < k := by exact_mod_cast hk
  have hp : (k:ℝ)^ε = (k:ℝ)^(ε/2) * (k:ℝ)^(ε/2) := by rw [← Real.rpow_add hpos,add_halves]
  change (D:ℝ)+14 ≤ (k:ℝ)^(ε/2) at hs
  have ht : (0:ℝ) ≤ D := Nat.cast_nonneg _
  change ((D + 3*(b+3)+1 : ℕ):ℝ) ≤ _
  rw [hp]
  push_cast
  nlinarith only [ht,hb,hs]

include hG hx in
theorem uniform_nearby_disks {τ : ℝ} (hτ : 0 < τ) :
    ∃ (ε : ℝ) (k₀ : ℕ), 0 < ε ∧ 1 ≤ k₀ ∧ ∀ k ≥ k₀, ∀ b : ℕ, (b:ℝ) ≤ (k:ℝ)^(ε/2) →
      ∀ P' : Finset (JetRing ((n+1)+(n+1))), (∀ f ∈ P', f ∈ tests (Fin ((n+1)+(n+1))) b) →
      ∀ z ∈ G.planeModel.F.affine ∩ Locus.positive P', ‖z‖ ≤ (2:ℝ)^b →
        ∃ Q, Locus.positive Q ⊆ Locus.positive P' ∩ ball z ((2:ℝ)^b)⁻¹ ∧ hG.ReturnDisk hx k ε τ Q z := by
  obtain ⟨ε,k₀,hε,hk,h⟩ := hG.uniform_returnDisk hx hτ
  obtain ⟨k₁,hk₁⟩ := eventually_atTop.mp (eventually_slack hε)
  refine ⟨ε,max k₀ k₁,hε,hk.trans (le_max_left _ _),?_⟩
  intro k hk b hb P' hP' z hz hn
  obtain ⟨Q,hQ,hsub,ht⟩ := RegionNear.exists_region b z hn hz.2 hP'
  exact ⟨Q,hsub,h k ((le_max_left _ _).trans hk) _ (hk₁ k ((le_max_right _ _).trans hk) b hb) Q ht z ⟨hz.1,hQ⟩⟩

end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic
