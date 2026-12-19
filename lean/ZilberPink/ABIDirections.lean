import ZilberPink.ABEJetGrid
import ZilberPink.AAEJacobian

/-!
# Integral directions for a chart defined by implicit equations

The basis in the chart need not be rational. Instead,
directions are specified in the free ambient coordinates.
-/

namespace ZilberPink.Precision.Locus

open Filter Coordinates Separation
open scoped Topology
noncomputable section

variable {n : ℕ} (s : Finset (Fin n))

def mask : Vec n →ₗ[ℂ] Vec n := LinearMap.pi fun i => if i ∈ s then 0 else LinearMap.proj i

theorem mask_apply (x : Vec n) (i : Fin n) : mask s x i = if i ∈ s then 0 else x i := by
  by_cases h : i ∈ s <;> simp [mask,h]

theorem mask_free (x : Vec n) : mask s x ∈ free s := fun i hi => by rw [mask_apply,if_pos hi]

def axes : Vec n →L[ℂ] Vec (dimension s) :=
  ((Module.finBasis ℂ (free s)).equivFun.toLinearMap.comp ((mask s).codRestrict _ (mask_free s))).toContinuousLinearMap

theorem directions_axes (x : Vec n) : directions s (axes s x) = mask s x :=
  congrArg Subtype.val ((Module.finBasis ℂ (free s)).equivFun.symm_apply_apply _)

theorem axes_surjective : Function.Surjective (axes s) := by
  intro v
  refine ⟨directions s v,directions_injective s ?_⟩
  rw [directions_axes]
  have h := (range_directions s _).mp ⟨v,rfl⟩
  ext i
  by_cases hi : i ∈ s
  · rw [mask_apply,if_pos hi,h i hi]
  rw [mask_apply,if_neg hi]

theorem mask_grid {j : ℕ} (v : Fin n → Fin j) (i : Fin n) : IsAlgebraic ℚ (mask s (Jets.grid v) i) := by
  rw [mask_apply]
  split
  · exact isAlgebraic_zero
  change IsAlgebraic ℚ ((v i).val : ℂ)
  rw [← map_natCast (algebraMap ℚ ℂ)]
  exact isAlgebraic_algebraMap _

def line {d : ℕ} (v : Vec d) : ℂ →L[ℂ] Vec d := (ContinuousLinearMap.id ℂ ℂ).smulRight v

theorem along_line {d : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : Vec d → E} (h : AnalyticAt ℂ f 0) (v : Vec d) :
    AnalyticAt ℂ (f ∘ line v) 0 ∧ ∀ᶠ t in 𝓝 0, fderiv ℂ (f ∘ line v) t 1 = fderiv ℂ f (line v t) v := by
  have ht : Tendsto (line v) (𝓝 0) (𝓝 0) := by simpa only [map_zero] using (line v).continuous.tendsto 0
  refine ⟨h.comp_of_eq ((line v).analyticAt _) (map_zero _),?_⟩
  filter_upwards [ht.eventually h.eventually_analyticAt] with t h
  rw [fderiv_comp _ h.differentiableAt (line v).differentiableAt,(line v).fderiv,ContinuousLinearMap.comp_apply]
  exact congrArg _ (one_smul ℂ v)

variable {s} {p : PolyField n} {x : Vec n} (C : Chart s p x)

theorem Chart.line_velocity (v : Vec n) :
    let x := C.c ∘ line (axes s v)
    ∀ᶠ t in 𝓝 0, fderiv ℂ x t 1 = (atPoint p (x t))⁻¹.mulVec (mask s v) := by
  let w := axes s v
  have ht : Tendsto (line w) (𝓝 0) (𝓝 0) := by simpa only [map_zero] using (line w).continuous.tendsto 0
  have hd : MvPolynomial.eval (C.c 0) (jac p).det ≠ 0 := by
    rw [C.center,RingHom.map_det]
    exact C.det
  have hn := ((jac p).det.continuous_eval.continuousAt.comp C.analytic.continuousAt).eventually_ne hd
  filter_upwards [(along_line C.analytic w).2,ht.eventually C.jacobian,ht.eventually hn] with t hv he hn
  change MvPolynomial.eval (C.c (line w t)) (jac p).det ≠ 0 at hn
  rw [RingHom.map_det] at hn
  change (atPoint p (C.c (line w t))).det ≠ 0 at hn
  change fderiv ℂ (C.c ∘ line w) t 1 = (atPoint p (C.c (line w t)))⁻¹.mulVec (mask s v)
  rw [hv,← directions_axes s v,← he,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hn),Matrix.one_mulVec]

end
end ZilberPink.Precision.Locus
