import ZilberPink.FlagDegreeMetric
import ZilberPink.FlagDegreeTests

/-!
# Local maximum principle for period minors in a global frame
-/

namespace ZilberPink.Coordinates.FlagDegree

open Matrix Filter HodgeMinors PlaneVariation Plucker PlaneFlag WeightedDisk
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

theorem test_congr {g u : ℂ → ℝ} {z : ℂ} (h : Test g z) (he : u =ᶠ[𝓝 z] g) : Test u z := by
  have h₀ := he.self_of_nhds
  refine ⟨h₀.symm ▸ h.nonneg,h.continuous.congr_of_eventuallyEq he,fun hz => ?_,fun a ha hm => ?_⟩
  · apply (h.divide (h₀.symm.trans hz)).congr_of_eventuallyEq
    filter_upwards [he] with t ht
    rw [ht]
  have hh : IsLocalMax (fun t => g t * ‖a t‖) z := by
    filter_upwards [he,hm] with t ht hn
    change u t * ‖a t‖ ≤ u z * ‖a z‖ at hn
    rwa [ht,h₀] at hn
  filter_upwards [he,h.max a ha hh] with t ht hn
  rwa [ht,h₀]

variable {X : Type} [TopologicalSpace X] {n r k : ℕ} {M : ProjectiveModel X n} {P : Finset ℂ}
    {f : ℂ → X} {V : Variation M r} {hf : Curve M P f} {F : Global V hf} {B : PolMat r}
    {p : ℤ} {e : Rows r k} {z : ℂ}

theorem Matches.ordinary (h : Matches F B) (he : Select V.label p e) (hz : z ∉ P) (s : Rows r k) :
    Test (FlagDegree.value (minor B e s) (metric F B e)) z := by
  let i := f z
  let H := V.H i ∘ f
  let U := F.C i
  have hi : z ∈ V.nativeChart P f i := ⟨hz,V.covers _⟩
  have hU := (V.nativeChart_open hf i).eventually_mem hi
  have hb : HasBranch V.weight V.label (V.Q i) H U z := by
    refine ⟨H,U,F.C_analytic hi,?_⟩
    filter_upwards [hU] with t ht
    refine ⟨⟨V.polarized _ _ ht.2,?_⟩,rfl,fun _ _ => rfl⟩
    exact V.transversality i 1 (f ∘ PuncturedLine.center t) (hf t ht.1).plot
      ((PuncturedLine.tendsto_center t).eventually (hf.near ht.1 (V.openPatch _ _ ht.2)))
  apply test_congr (hb.test he s s 0)
  filter_upwards [hU] with t ht
  let A := V.transition ht.2 (V.covers _)
  have hstep : step V.label (A.l * V.H (f t) (f t)) p = step V.label (H t) p :=
    (columnSpace_mul ..).trans (V.transition_step ht.2 (V.covers _) p)
  have hu : U t * A.l = (F.F t)⁻¹ := by
    change (F.F t)⁻¹ * A.l⁻¹ * A.l = _
    rw [mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr A.det_left_ne_zero),mul_one]
  exact h.test he ht.1 s A (V.isometry _ _ _ ht.2 (V.covers _))
    (H := H) (U := U) (t := t) (V.polarized _ _ ht.2).basis hstep hu

end
end ZilberPink.Coordinates.FlagDegree
