import ZilberPink.ZLJacobian
import ZilberPink.ConstantRank

/-!
# A smooth fiber of a completed polynomial coordinate map
-/

namespace ZilberPink.Precision.Locus

open Filter Coordinates Separation Module
open scoped Topology
noncomputable section

variable {n : ℕ} (s : Finset (Fin n))

/-- The coordinates in `s` are held fixed. -/
def free : Submodule ℂ (Vec n) where
  carrier := {v | ∀ i ∈ s, v i = 0}
  zero_mem' := by simp
  add_mem' := fun ha hb i hi => by simp [ha i hi,hb i hi]
  smul_mem' := fun a _ hv i hi => by simp [hv i hi]

def dimension := finrank ℂ (free s)

def directions : Vec (dimension s) →L[ℂ] Vec n :=
  (free s).subtypeL.comp (finBasis ℂ (free s)).equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem directions_injective : Function.Injective (directions s) :=
  Subtype.val_injective.comp (finBasis ℂ (free s)).equivFun.symm.injective

theorem range_directions (v : Vec n) : v ∈ Set.range (directions s) ↔ v ∈ free s := by
  let e := (finBasis ℂ (free s)).equivFun
  constructor
  · rintro ⟨u,rfl⟩
    exact (e.symm u).property
  exact fun hv => ⟨e ⟨v,hv⟩,congrArg Subtype.val (e.symm_apply_apply _)⟩

structure Chart (p : PolyField n) (x : Vec n) where
  det : (atPoint p x).det ≠ 0
  c : Vec (dimension s) → Vec n
  q : Vec n → Vec (dimension s)
  analytic : AnalyticAt ℂ c 0
  center : c 0 = x
  back : AnalyticAt ℂ q x
  zero : q x = 0
  equation : ∀ᶠ t in 𝓝 0, values p (c t) = values p x + directions s t
  recovers : ∀ᶠ y in 𝓝 x, values p y - values p x ∈ free s → c (q y) = y

theorem exists_chart {p : PolyField n} {x : Vec n} (hd : (atPoint p x).det ≠ 0) :
    Nonempty (Chart s p x) := by
  let F := values p
  have hF : AnalyticAt ℂ F x := analytic_values p x
  have hi : Function.Injective (fderiv ℂ F x).toLinearMap := by
    intro v w he
    change fderiv ℂ (values p) x v = fderiv ℂ (values p) x w at he
    simp only [fderiv_values] at he
    exact Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd)) he
  let e := (LinearEquiv.ofBijective (fderiv ℂ F x).toLinearMap
    ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩).toContinuousLinearEquiv
  have hD : HasStrictFDerivAt F e.toContinuousLinearMap x := hF.hasStrictFDerivAt
  let H := hD.localInverse F e x
  have hH : AnalyticAt ℂ H (F x) :=
    (hD.toOpenPartialHomeomorph F).analyticAt_symm' hD.mem_toOpenPartialHomeomorph_source
      hF hD.hasFDerivAt.fderiv
  obtain ⟨P,hP⟩ := (directions s).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (directions_injective s))
  let Q := P.toContinuousLinearMap
  have he (v) (hv : v ∈ free s) : directions s (Q v) = v := by
    obtain ⟨u,rfl⟩ := (range_directions s v).mpr hv
    exact congrArg (directions s) (DFunLike.congr_fun hP u)
  let B := fun t => F x + directions s t
  have hB : AnalyticAt ℂ B 0 := analyticAt_const.add ((directions s).analyticAt 0)
  have hB₀ : B 0 = F x := by simp [B]
  refine ⟨⟨hd,H ∘ B,fun y => Q (F y - F x),hH.comp_of_eq hB hB₀,
    (congrArg H hB₀).trans hD.localInverse_apply_image,
    (Q.analyticAt _).comp (hF.sub analyticAt_const),by simp,?_,?_⟩⟩
  · have ht : Tendsto B (𝓝 0) (𝓝 (F x)) := hB₀ ▸ hB.continuousAt.tendsto
    exact ht.eventually hD.eventually_right_inverse
  filter_upwards [hD.eventually_left_inverse] with y hy hv
  change H (F x + directions s (Q (F y - F x))) = y
  rw [he _ hv]
  change H (F x + (F y - F x)) = y
  rw [add_comm,sub_add_cancel]
  exact hy

variable {s} {p : PolyField n} {x : Vec n} (L : Chart s p x)

theorem Chart.jacobian : ∀ᶠ t in 𝓝 0, ∀ v,
    (atPoint p (L.c t)).mulVec (fderiv ℂ L.c t v) = directions s v := by
  have he : values p ∘ L.c =ᶠ[𝓝 0] fun t => values p x + directions s t := L.equation
  filter_upwards [he.eventuallyEq_nhds,L.analytic.eventually_analyticAt] with t ht ha v
  have hh := ht.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ (analytic_values _ _).differentiableAt ha.differentiableAt,
    fderiv_const_add,(directions s).fderiv] at hh
  rw [← fderiv_values]
  exact DFunLike.congr_fun hh v

theorem Chart.immersed : Function.Injective (fderiv ℂ L.c 0) := by
  intro v w hv
  apply directions_injective s
  rw [← L.jacobian.self_of_nhds v,← L.jacobian.self_of_nhds w,hv]

theorem Chart.tangent (v : Vec n) :
    v ∈ Set.range (fderiv ℂ L.c 0) ↔ (atPoint p x).mulVec v ∈ free s := by
  have hh := L.jacobian.self_of_nhds
  rw [L.center] at hh
  rw [← range_directions]
  constructor
  · rintro ⟨w,rfl⟩
    exact ⟨w,(hh w).symm⟩
  rintro ⟨w,hw⟩
  exact ⟨w,Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr L.det)) ((hh w).trans hw)⟩

end
end ZilberPink.Precision.Locus
