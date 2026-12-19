import ZilberPink.YPBasis
import ZilberPink.AffineLine
import ZilberPink.ComplexTopology

/-!
# Classical points of the affine line model
-/

namespace ZilberPink.Coordinates.AffineLine

open Set PathCover

variable (P : Finset ℂ)

noncomputable def classicalLine : punctured P ≃ₜ (model P).Points where
  toFun w := (model P).point (of w.val w.property)
  invFun u := ⟨coord ((model P).value u),coord_notMem _⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    let f : punctured P → Vec 1 := fun w _ => w.val
    have hc : Continuous f := continuous_pi fun _ => continuous_subtype_val
    have hh : ∀ w, f w ∈ domain P := fun w => w.property
    have ht := (ProjectiveModel.continuousOn_point_of_plots
      (fun t (ht : t ∈ domain P) => plot_translate ht)).comp_continuous hc hh
    refine ht.congr fun w => ?_
    exact congrArg (model P).point (coord_injective (coord_plot (hh w)))
  continuous_invFun := by
    have h : Continuous ((model P).chart 0 ∘ (model P).value) :=
      continuous_iff_continuousAt.mpr fun u =>
        (model P).continuousAt_chart (j := 0) (x := (model P).value u) (by simp)
    have hc : Continuous (fun u : (model P).Points => coord ((model P).value u)) := by
      refine ((continuous_apply (1 : Fin 2)).comp h).congr fun u => ?_
      simp [Function.comp_def]
    exact hc.subtype_mk _

end ZilberPink.Coordinates.AffineLine
