import ZilberPink.LegendreModularPeriod
import ZilberPink.LegendreLocalRank

/-!
# The j-invariant on the level-one modular quotient

All six Legendre parameters above one j-value give the same
modular class. Openness of the rational j-function gives a
continuous section without choosing a continuous parameter.
Its image is closed, and the nonvanishing period derivative
makes it open.
-/

namespace ZilberPink.Legendre.Modular

open Function Set Filter
open scoped Topology UpperHalfPlane MatrixGroups
noncomputable section

def toJ : Space → ℂ := Quotient.lift (fun z : ℍ => Delta.J z + 768)
  (fun _ _ h => congrArg (· + 768) (J_eq (Quotient.sound h)))

theorem continuous_toJ : Continuous toJ := by
  apply continuous_quot_lift
  apply continuous_iff_continuousAt.mpr
  intro z
  exact ((Delta.modular_J.analytic _ z.im_pos).continuousAt.comp
    UpperHalfPlane.continuous_coe.continuousAt).add continuousAt_const

theorem toJ_period {x : ℂ} (hx : x ≠ 0) (hx' : x ≠ 1) : toJ (period x) = jInvariant x := by
  have hp := Patch.covers hx hx'
  rw [period,classOf,UpperHalfPlane.ofComplex_apply_of_im_pos ((Patch.pick x).positive_value hp)]
  exact Delta.J_patch _ hp

def fromJ (w : ℂ) : Space := period (exists_jInvariant w).choose

theorem fromJ_jInvariant {x : ℂ} (hx : x ≠ 0) (hx' : x ≠ 1) :
    fromJ (jInvariant x) = period x := by
  obtain ⟨hy,hy',he⟩ := (exists_jInvariant (jInvariant x)).choose_spec
  exact period_of_jInvariant hx hx' hy hy' he

theorem continuous_fromJ : Continuous fromJ := by
  apply continuous_iff_continuousAt.mpr
  intro w
  obtain ⟨x,hx,hx',rfl⟩ := exists_jInvariant w
  have he : fromJ ∘ jInvariant =ᶠ[𝓝 x] period := by
    filter_upwards [eventually_ne_nhds hx,eventually_ne_nhds hx'] with y hy hy'
    exact fromJ_jInvariant hy hy'
  change map fromJ (𝓝 (jInvariant x)) ≤ 𝓝 (fromJ (jInvariant x))
  rw [← map_nhds_jInvariant hx hx',map_map]
  exact (continuousAt_period hx hx').congr_of_eventuallyEq he

theorem toJ_fromJ (w : ℂ) : toJ (fromJ w) = w := by
  obtain ⟨x,hx,hx',rfl⟩ := exists_jInvariant w
  rw [fromJ_jInvariant hx hx',toJ_period hx hx']

private theorem closed_range : IsClosed (range fromJ) := by
  have he : range fromJ = {z | fromJ (toJ z) = z} := by
    ext z
    constructor
    · rintro ⟨w,rfl⟩
      exact congrArg fromJ (toJ_fromJ w)
    exact fun h => ⟨toJ z,h⟩
  rw [he]
  exact isClosed_eq (continuous_fromJ.comp continuous_toJ) continuous_id

private theorem open_range : IsOpen (range fromJ) := by
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨w,rfl⟩
  obtain ⟨x,hx,hx',rfl⟩ := exists_jInvariant w
  let i := Patch.pick x
  have hi : x ∈ i.region := Patch.covers hx hx'
  let z : ℍ := ⟨i.value x,i.positive_value hi⟩
  have hp : fromJ (jInvariant x) = project z := by
    rw [fromJ_jInvariant hx hx',period_eq i hi hx hx',classOf,
      UpperHalfPlane.ofComplex_apply_of_im_pos (i.positive_value hi)]
  have hu : ∀ᶠ t in 𝓝 (i.value x), classOf t ∈ range fromJ := by
    rw [← (i.analytic_value hi).hasStrictDerivAt.map_nhds_eq (i.deriv_value_ne hi),eventually_map]
    filter_upwards [i.isOpen.mem_nhds hi,eventually_ne_nhds hx,eventually_ne_nhds hx'] with t ht h₀ h₁
    exact ⟨jInvariant t,(fromJ_jInvariant h₀ h₁).trans (period_eq i ht h₀ h₁)⟩
  have hv := (UpperHalfPlane.continuous_coe.tendsto z).eventually hu
  simp only [classOf,UpperHalfPlane.ofComplex_apply] at hv
  rw [hp]
  exact isOpenMap_project.nhds_le z hv

theorem fromJ_toJ (z : Space) : fromJ (toJ z) = z := by
  have he := IsClopen.eq_univ ⟨closed_range,open_range⟩ (range_nonempty fromJ)
  obtain ⟨w,rfl⟩ := (show z ∈ range fromJ by rw [he]; trivial)
  rw [toJ_fromJ]

/-- The invariant J + 768 identifies the level-one topological quotient with ℂ. -/
def homeomorph : Space ≃ₜ ℂ where
  toFun := toJ
  invFun := fromJ
  left_inv := fromJ_toJ
  right_inv := toJ_fromJ
  continuous_toFun := continuous_toJ
  continuous_invFun := continuous_fromJ

end
end ZilberPink.Legendre.Modular
