import ZilberPink.WeilEnergyFrame
import ZilberPink.WeilDiskForm
import ZilberPink.YGCovering
import ZilberPink.YHBase

/-!
# Canonical metrics from a variation and a planar covering

The marking is a map of this covering into the based path space of
the variation. Smooth local forms are obtained from any plane atlas.
-/

namespace ZilberPink.Coordinates.Variation

open Matrix Energy Hermitian PathCover Filter Set Function
open scoped Matrix.Norms.Elementwise Topology ComplexOrder

noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {x : X}

variable {G Ω : Type*} [Group G] [TopologicalSpace Ω] (Z : FlatCover G Ω)

structure WeilMarking (M : ProjectiveModel X n) (x : X) where
  lift : Ω → Total (M.point x)
  cont : Continuous lift
  action : G →* FundamentalGroup M.Points (M.point x)
  deck : ∀ g q, lift (Z.deck g q) = PathCover.deck (action g) (lift q)
  holo : ∀ (L : ℂ → Ω) (t : ℂ), ContinuousAt L t → AnalyticAt ℂ (Z.z ∘ L) t →
    M.HolomorphicCurveAt (fun s => M.value (lift (L s)).proj) t

variable {Z} (A : WeilMarking Z M x)

def weilMatrices : G →* Mat r := (V.piMatrices (M.point x)).comp A.action

theorem horizontal_weilLift (L : ℂ → Ω) (t : ℂ) (hc : ContinuousAt L t)
    (ha : AnalyticAt ℂ (Z.z ∘ L) t) :
    PuncturedLine.HorizontalAt V.weight V.label (V.Q x) (V.weilFrame ∘ A.lift ∘ L) t :=
  V.horizontal_weilFrame (A.cont.continuousAt.comp hc) (A.holo L t hc ha)

theorem analyticAt_weil_chart (B : PlaneChart Z.z) {t : ℂ} (ht : t ∈ B.domain) :
    AnalyticAt ℝ (V.weilValue ∘ A.lift ∘ B.lift) t := by
  apply DiskMetric.analyticAt_weil
  filter_upwards [B.open_domain.mem_nhds ht] with z hz
  have he : id =ᶠ[𝓝 z] Z.z ∘ B.lift := by
    filter_upwards [B.open_domain.mem_nhds hz] with y hy
    exact (B.proj y hy).symm
  exact V.horizontal_weilLift A B.lift z B.cont.continuousAt (analyticAt_id.congr he)

def weilMetric : FlatMetric Z (V.weilMatrices A) := by
  let B := PlaneAtlas.ofCovering Z.open_base Z.cover
  exact {
    value := V.weilValue ∘ A.lift
    pos := fun _ => V.weilValue_pos _
    localForm := fun q => V.weilValue ∘ A.lift ∘ (B.chart q).lift
    smooth := fun q => (V.analyticAt_weil_chart A _ ((B.chart q).project (B.mem q))).contDiffAt
    agrees := fun q => by
      filter_upwards [(B.chart q).open_image.mem_nhds (B.mem q)] with p hp
      exact congrArg (V.weilValue ∘ A.lift) ((B.chart q).recover hp).symm
    equivariant := fun g q => by
      change V.weilValue (A.lift (Z.deck g q)) = _
      rw [A.deck,V.weilValue_deck]
      rfl }

@[simp] theorem weilMetric_value (q : Ω) :
    (V.weilMetric A).value q = V.weilValue (A.lift q) := rfl

theorem analyticAt_weilMetric (q : Ω) :
    AnalyticAt ℝ ((V.weilMetric A).localForm q) (Z.z q) := by
  let B := PlaneAtlas.ofCovering Z.open_base Z.cover
  exact V.analyticAt_weil_chart A _ ((B.chart q).project (B.mem q))

end
end ZilberPink.Coordinates.Variation
