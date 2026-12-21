import ZilberPink.BKUSupportProject
import ZilberPink.BKUSupportReturn

/-!
# Local equations on a flat summand
-/

namespace ZilberPink.Fuchsian.Realization

open Filter Coordinates AffineLine Matrix CurveSymmetry PlaneVariation
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {A : ℂ → Mat r} {V : Variation (model P) r}
    (R : Realization V A) (x : Space P) (E : Mat r)

theorem conjugation_product (X Y : Mat r) :
    ∀ᶠ t in 𝓝 (coord x), R.conjugation x (X*Y) t = R.conjugation x X t * R.conjugation x Y t :=
  (R.equation_near x).mono fun _ h => conjugation_mul h.1 X Y

theorem conjugation_support (S : Mat r) :
    ∀ᶠ t in 𝓝 (coord x), R.conjugation x (E*S*E) t =
      R.conjugation x E t * R.conjugation x S t * R.conjugation x E t := by
  filter_upwards [R.conjugation_product x (E*S) E,R.conjugation_product x E S] with t h h'
  rw [h,h']

theorem conjugation_idempotent (he : E*E = E) :
    ∀ᶠ t in 𝓝 (coord x), R.conjugation x E t * R.conjugation x E t = R.conjugation x E t :=
  (R.conjugation_product x E E).mono fun _ h => h.symm.trans (by rw [he])

theorem conjugation_parabolic (hf : FlatForm.Adapted R (fun _ => 1))
    (hc : ∀ T ∈ V.genericGroup x, Commute E T) :
    ∀ᶠ t in 𝓝 (coord x), R.conjugation x E t ∈ parabolicSpace V.label 1 := by
  have h := (V.exists_genericGroup_near (smooth P) (V.openPatch x x (V.covers x))).1
  have hh : (model P).Near (line P (coord x))
      (fun y => y ∈ V.patch x ∧ V.markedGroup x y ⊆ V.genericGroup x) := by
    rw [line_coord]
    unfold Variation.GroupGerm at h
    exact h.mono fun _ he => he (Set.mem_univ _)
  filter_upwards [(line_curve P).near (coord_notMem x) hh,hf.flat_steps x,R.equation_near x] with t ht hs hd
  have hb := (V.polarized _ _ ht.1).basis
  have hg := lieSpace_mono (V.markedGroup_rational ht.1) (V.rational_genericGroup (smooth P) x) ht.2
    (grade_mem_lie _ _ _ hb)
  have hp : E ∈ parabolicSpace V.label (V.H x (line P t)) :=
    EndHodge.parabolic_of_commute_grade hb E (commute_lie hc hg).eq
  have he : ∀ p, step V.label (R.C x t)⁻¹ p = step V.label (V.H x (line P t)) p := by
    simpa only [FlatForm.flat,mul_one] using hs.2
  rw [← parabolicSpace_eq_of_step_eq he] at hp
  let C := R.C x t
  have hu : IsUnit C.det := isUnit_iff_ne_zero.mpr hd.1
  apply (lowerCoordinates_eq_zero_iff V.label 1 _ (by simp)).mp
  have hm := (lowerCoordinates_eq_zero_iff V.label C⁻¹ _ (C.isUnit_nonsing_inv_det hu)).mpr hp
  funext ij
  have hk := congrFun hm ij
  change ((C⁻¹)⁻¹ * E * C⁻¹) _ _ = 0 at hk
  change ((1:Mat r)⁻¹ * (C * E * C⁻¹) * 1) _ _ = 0
  rw [inv_one,one_mul,mul_one]
  rwa [nonsing_inv_nonsing_inv _ hu] at hk

def supportConnection (t : ℂ) := adjusted (R.conjugation x E t) (A t)

theorem analytic_supportConnection : AnalyticAt ℂ (R.supportConnection x E) (coord x) := by
  have hc := R.analytic_connection (coord_notMem x)
  have hu : AnalyticAt ℂ (fun t => 1 - R.conjugation x E t) (coord x) :=
    analyticAt_const.sub (R.analytic_conjugation x E)
  exact hc.sub ((hu.mul hc).mul hu)

theorem supportConnection_sub (hf : FlatForm.Adapted R (fun _ => 1)) (he : E*E = E)
    (hc : ∀ T ∈ V.genericGroup x, Commute E T) :
    ∀ᶠ t in 𝓝 (coord x), R.supportConnection x E t - R.projected x E t ∈ parabolicSpace V.label 1 := by
  have hp := R.conjugation_parabolic x E hf hc
  filter_upwards [R.conjugation_idempotent x E he,eventually_eventually_nhds.mpr hp,R.deriv_conjugation x E] with t h₁ h₂ h₃
  exact adjusted_sub_mem h₁ h₂.self_of_nhds (parabolic_derivative h₃ h₂)

theorem deriv_support (he : E*E = E) (S : Mat r) :
    ∀ᶠ t in 𝓝 (coord x), HasDerivAt (R.conjugation x (E*S*E))
      (R.supportConnection x E t * R.conjugation x (E*S*E) t -
        R.conjugation x (E*S*E) t * R.supportConnection x E t) t := by
  filter_upwards [R.deriv_conjugation x (E*S*E),R.conjugation_support x E S,R.conjugation_idempotent x E he] with t hd ht hi
  rw [ht,supportConnection,adjusted_bracket hi,← ht]
  exact hd

end
end ZilberPink.Fuchsian.Realization
