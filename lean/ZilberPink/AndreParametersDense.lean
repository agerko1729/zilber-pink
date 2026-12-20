import ZilberPink.AndreSpecialCurves
import ZilberPink.AndreParametersPattern
import ZilberPink.AndreParametersProjection
import ZilberPink.EllipticFactorClassification
import ZilberPink.SliceDominanceDense

/-!
# Density of simultaneous CM points on special sets in products of elliptic lines
-/

namespace ZilberPink.Legendre.Factors

open Set Coordinates AffineLine
noncomputable section

theorem dense_CM_parameters : Dense {x : Space twice | coord x ∈ exceptional} := by
  intro x
  by_contra hn
  let T := {x : Space twice | coord x ∈ exceptional}
  have hh : ¬(whole (Space twice) : Set (Space twice)) ⊆ closure T :=
    fun he => hn (he (mem_univ _))
  exact PeriodSquare.infinite_CM_parameters
    (((model twice).finite_proper_curve (sdim_whole twice).le isClosed_closure (subset_univ _) hh).subset subset_closure)

variable {I : Type} [Finite I] {S D : ModelObj} {f : I → S.X → Space twice}
    {g : S.X → D.X} {W : WeightedVariation S.M 1} (P : Parameters W (values f))
    (hg : S.M.RegularInCharts D.M g) (hf : ∀ i, S.M.RegularInCharts line.M (f i))
    (hi : Function.Injective (fun x => (g x,values f x)))
include P hg hf hi

theorem Parameters.dense_CM_of_dimension {Y : Subvariety S.X}
    (hd : sdim Y = sdim (whole D.X) + W.V.data.a Y) :
    closure {x ∈ (Y : Set S.X) | ∀ i, values f x i ∈ exceptional} = (Y : Set S.X) := by
  obtain ⟨x,hx,h,he⟩ := P.domain_pattern hf Y
  let k := (parameterClasses (values f x)).ncard
  obtain ⟨v,hv⟩ := exists_representatives (values f x)
  let F := S.powerMap D line g (f ∘ v)
  let B := D.power line k
  have hF : S.M.RegularInCharts B.M F := S.regular_powerMap D line hg (fun i => hf (v i))
  have hA : hF.imageClosure Y = whole B.X := by
    have hs := S.image_dimension_of_finite_fiber B hF hx (h.finite_fiber hi hv (F x))
    have ht : sdim (whole B.X) = sdim Y := by
      rw [D.dim_power,show sdim (whole line.X) = 1 from sdim_whole twice,mul_one,hd,he]
    by_contra hn
    have hh := sdim_strictMono B.smooth.1 (lt_of_le_of_ne (le_whole (hF.imageClosure Y)) hn)
    omega
  let H := {x : B.X | ∀ j, coord (D.slot line k j x) ∈ exceptional}
  have ht : Dense H := D.dense_slots line dense_CM_parameters k
  refine subset_antisymm (closure_minimal (fun _ hy => hy.1) Y.isClosed)
    (hF.subset_closed_of_dense_image Y (H:=H) (by rw [hA]; exact subset_univ _) (fun t _ => ht t)
      isClosed_closure ?_)
  rintro y ⟨hy,hc⟩
  refine subset_closure ⟨hy,h.cm_of_representatives hy hv ?_⟩
  intro j
  have h₁ : D.slot line k j (F y) = f (v j) y := S.slot_powerMap D line g (f ∘ v) j y
  change coord (f (v j) y) ∈ exceptional
  rw [← h₁]
  exact hc j

theorem Parameters.dense_CM_of_special (hd : sdim (whole S.X) = sdim (whole D.X) + Nat.card I)
    {Y : Subvariety S.X} (hs : Y ∈ W.V.data.special) :
    closure {x ∈ (Y : Set S.X) | ∀ i, values f x i ∈ exceptional} = (Y : Set S.X) :=
  P.dense_CM_of_dimension hg hf hi ((P.special_iff_dimension hg hf hi hd Y).mp hs)

end
end ZilberPink.Legendre.Factors
