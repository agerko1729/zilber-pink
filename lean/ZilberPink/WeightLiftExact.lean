import ZilberPink.WeightLiftRank
import ZilberPink.WeightLiftPeriod
import ZilberPink.HodgeProductWeightOne
import ZilberPink.UpperChartsQuadratic
import ZilberPink.EAClasses
import ZilberPink.EALow

/-!
# Exact numerical invariants in pure weight one

The constant factor has zero-dimensional flag orbit. Joint
orbit ranks therefore equal the ranks before changing weight.
On a smooth base this preserves special subvarieties and
numerical atypicality. The filtration indices may be arbitrary.
-/

namespace ZilberPink.Coordinates.Variation

noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)

theorem constantElliptic_pointOrbitRank (x : X) : (constantElliptic M).pointOrbitRank x = 0 := by
  apply Filtered.rank_eq_zero_of_le
  exact (UpperCharts.lie_iff_quadratic (τ:=Complex.I) (by simp)).mpr ⟨0,-1,by simp⟩

def weightOneRealization : WeightedVariation M 1 := V.endomorphisms.weightOneLift rfl

variable [IrreducibleSpace X]

theorem constantElliptic_orbit (Z : Subvariety X) : (constantElliptic M).data.a Z = 0 := by
  obtain ⟨x,_,he⟩ := ((constantElliptic M).domain_isGreatest Z).1
  exact he.symm.trans (constantElliptic_pointOrbitRank x)

theorem weightOneLift_orbit (hw : V.weight = 0) (Z : Subvariety X) :
    (V.weightOneLift hw).V.data.a Z = V.data.a Z := by
  apply le_antisymm _ ((V.weightOneLift_representation hw).orbit_le Z)
  let W := constantElliptic M
  change (V.pairedTensor W hw).data.a Z ≤ V.data.a Z
  rw [V.pairedTensor_orbit W hw (by decide)]
  have he := V.endomorphisms.directSum_domain_le W.endomorphisms rfl Z
  rwa [V.endomorphisms_orbit,W.endomorphisms_orbit,constantElliptic_orbit,add_zero] at he

theorem weightOneLift_period (hw : V.weight = 0) (Z : Subvariety X) :
    (V.weightOneLift hw).V.data.p Z = V.data.p Z :=
  V.pairedTensor_constant_period hw (UpperCharts.polarized (τ:=Complex.I) (by simp)) (by decide) Z

theorem weightOneRealization_orbit (Z : Subvariety X) : V.weightOneRealization.V.data.a Z = V.data.a Z :=
  (V.endomorphisms.weightOneLift_orbit rfl Z).trans (V.endomorphisms_orbit Z)

theorem weightOneRealization_period (Z : Subvariety X) : V.weightOneRealization.V.data.p Z = V.data.p Z :=
  (V.endomorphisms.weightOneLift_period rfl Z).trans (V.endomorphisms_period Z)

theorem weightOneRealization_defect : V.weightOneRealization.V.data.e = V.data.e :=
  funext fun Z => congrArg (· - sdim Z) (V.weightOneRealization_orbit Z)

theorem weightOneRealization_finiteOptima : V.weightOneRealization.V.FiniteOptima ↔ V.FiniteOptima := by
  unfold FiniteOptima
  rw [V.weightOneRealization_defect]

theorem weightOneRealization_special (hs : M.Smooth) :
    V.weightOneRealization.V.data.special = V.data.special :=
  V.weightOneRealization.V.special_eq_of_orbit_shift hs (c:=0)
    fun Z => by rw [V.weightOneRealization_orbit,add_zero]

theorem weightOneRealization_numerical (hs : M.Smooth) :
    V.weightOneRealization.V.data.numerical = V.data.numerical := by
  have he (Z : Subvariety X) : V.weightOneRealization.V.data.δ Z = V.data.δ Z :=
    congrArg₂ (· - ·) (V.weightOneRealization_orbit Z) (V.weightOneRealization_period Z)
  ext Z
  change (Z ∈ _ ∧ V.weightOneRealization.V.data.δ Z < V.weightOneRealization.V.data.δ (whole X)) ↔
    (Z ∈ _ ∧ V.data.δ Z < V.data.δ (whole X))
  rw [V.weightOneRealization_special hs,he,he]

end
end ZilberPink.Coordinates.Variation
