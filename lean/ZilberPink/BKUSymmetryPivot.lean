import ZilberPink.BKUSymmetrySpace
import ZilberPink.BKUSymmetryVelocity

/-!
# An analytic scalar for the tangent of a flag curve
-/

namespace ZilberPink.Fuchsian

open Filter Coordinates AffineLine Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Realization

variable {P : Finset ℂ} {r : ℕ} {A : ℂ → Mat r} {V : Variation (model P) r}
    (R : Realization V A) (x : Space P)

/-- A constant matrix in Betti coordinates, expressed in the given frame. -/
def conjugation (S : Mat r) (t : ℂ) : Mat r := R.C x t * S * (R.C x t)⁻¹

theorem analytic_conjugation (S : Mat r) : AnalyticAt ℂ (R.conjugation x S) (coord x) :=
  ((FlatForm.analytic_frame R x).mul analyticAt_const).mul
    (Infinitesimal.analytic_inv_family (FlatForm.analytic_frame R x) (R.det x))

theorem deriv_conjugation (S : Mat r) :
    ∀ᶠ t in 𝓝 (coord x), HasDerivAt (R.conjugation x S)
      (A t * R.conjugation x S t - R.conjugation x S t * A t) t :=
  (R.equation_near x).mono fun _ h => horizontal_of_frames S h.2 h.2 h.1 EventuallyEq.rfl

theorem commutator_conjugation (S T : Mat r) :
    ∀ᶠ t in 𝓝 (coord x), R.conjugation x (S*T - T*S) t =
      R.conjugation x S t * R.conjugation x T t - R.conjugation x T t * R.conjugation x S t := by
  filter_upwards [R.equation_near x] with t ht
  simp only [conjugation,mul_sub,sub_mul,mul_assoc,nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr ht.1)]

theorem symmetry_ratio (hn : A (coord x) ∉ parabolicSpace V.label 1)
    {S : Mat r} (hS : S ∈ R.symmetries x) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u (coord x) ∧
      ∀ᶠ t in 𝓝 (coord x), R.conjugation x S t - u t • A t ∈ parabolicSpace V.label 1 := by
  let L := LinearMap.toContinuousLinearMap (lowerCoordinates V.label 1)
  have ha : L (A (coord x)) ≠ 0 := fun he => hn ((lowerCoordinates_eq_zero_iff V.label 1 _ (by simp)).mp he)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  change L (A (coord x)) i ≠ 0 at hi
  let f := fun t => L (R.conjugation x S t) i
  let g := fun t => L (A t) i
  have hf : AnalyticAt ℂ f (coord x) :=
    analyticAt_pi_iff.mp ((L.analyticAt _).comp (R.analytic_conjugation x S)) i
  have hg : AnalyticAt ℂ g (coord x) :=
    analyticAt_pi_iff.mp ((L.analyticAt _).comp (R.analytic_connection (coord_notMem x))) i
  refine ⟨fun t => f t / g t,hf.div hg hi,?_⟩
  change ∀ᶠ t in 𝓝 (coord x), CurveSymmetry.minors V.label (R.C x t) (A t) S = 0 at hS
  filter_upwards [hS,hg.continuousAt.eventually_ne hi] with t ht he
  apply (lowerCoordinates_eq_zero_iff V.label 1 _ (by simp)).mp
  rw [map_sub,map_smul,sub_eq_zero]
  funext j
  change L (R.conjugation x S t) j = f t / g t * L (A t) j
  rw [div_mul_eq_mul_div,eq_div_iff he]
  exact sub_eq_zero.mp (congrFun ht (j,i))

theorem symmetry_line (hf : FlatForm.Adapted R (fun _ => 1)) (hn : A (coord x) ∉ parabolicSpace V.label 1) :
    ∃ T ∈ lieSpace (V.rational_genericGroup (smooth P) x),
      ∀ S ∈ R.symmetries x, ∃ c : ℂ, S - c • T ∈ parabolicSpace V.label (V.H x x) := by
  obtain ⟨T,hT,hp⟩ := hf.velocity x
  let C := R.C x (coord x)
  let U := C⁻¹ * A (coord x) * C
  let F := parabolicSpace V.label (V.H x x)
  have hd : IsUnit C.det := isUnit_iff_ne_zero.mpr (R.det x)
  refine ⟨T,hT,fun S hs => ?_⟩
  obtain ⟨c,hc⟩ := CurveSymmetry.parabolic_of_zero V.label hn hs.self_of_nhds
  have hu : S - c • U ∈ F := (hf.parabolic_iff x _).mp (by
    change C * (S - c • U) * C⁻¹ ∈ parabolicSpace V.label 1
    simpa only [U,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_assoc,
      mul_nonsing_inv_cancel_left _ _ hd,mul_nonsing_inv _ hd,mul_one] using hc)
  refine ⟨c,?_⟩
  have he : S - c • T = (S - c • U) + c • (U - T) := by module
  rw [he]
  exact F.add_mem hu (F.smul_mem c hp)

end Realization
end
end ZilberPink.Fuchsian
