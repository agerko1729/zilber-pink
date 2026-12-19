import ZilberPink.HodgeProductRecovery
import ZilberPink.UpperChartsPolarized
import ZilberPink.MXSlots
import ZilberPink.TRProjection

/-!
# Presenting orbit drops in weight one

For weight zero, tensor with the constant rank-two structure
of slope i and adjoin that constant structure. For arbitrary
pure weight, first pass to endomorphisms. Weight one here does
not impose any further restriction on the filtration indices.
-/

namespace ZilberPink.Coordinates.Variation

noncomputable section
variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)

def constantElliptic (M : ProjectiveModel X n) : Variation M 2 :=
  constantVariation M 1 UpperCharts.label UpperCharts.form (UpperCharts.splitting Complex.I)
    (UpperCharts.polarized (by simp))

def weightOneLift (hw : V.weight = 0) : WeightedVariation M 1 :=
  ⟨_,V.pairedTensor (constantElliptic M) hw,V.pairedTensor_weight _ hw⟩

theorem weightOneLift_representation (hw : V.weight = 0) : (V.weightOneLift hw).V.LocalHodgeRepresentation V :=
  V.pairedTensor_representation _ hw (by decide)

variable [IrreducibleSpace X]

theorem weightOneLift_increment (hw : V.weight = 0) (hs : M.Smooth) {Z Y : Subvariety X} (h : Z ≤ Y) :
    V.data.a Y - V.data.a Z ≤ (V.weightOneLift hw).V.data.a Y - (V.weightOneLift hw).V.data.a Z := by
  have he := (V.weightOneLift_representation hw).increment hs h
  omega

theorem exists_weightOne_increments (hs : M.Smooth) :
    ∃ W : WeightedVariation M 1, ∀ {Z Y : Subvariety X}, Z ≤ Y →
      V.data.a Y - V.data.a Z ≤ W.V.data.a Y - W.V.data.a Z := by
  refine ⟨V.endomorphisms.weightOneLift rfl,fun {Z Y} h => ?_⟩
  have he := V.endomorphisms.weightOneLift_increment rfl hs h
  rwa [V.endomorphisms_orbit,V.endomorphisms_orbit] at he

theorem exists_weightOne_point_drops [T1Space X] (hs : M.Smooth) :
    ∃ W : WeightedVariation M 1, ∀ x : X,
      V.data.a (whole X) - V.data.a (ZilberPink.point x) ≤
      W.V.data.a (whole X) - W.V.data.a (ZilberPink.point x) := by
  obtain ⟨W,hW⟩ := V.exists_weightOne_increments hs
  exact ⟨W,fun x => hW (le_whole (ZilberPink.point x))⟩

end
end ZilberPink.Coordinates.Variation
