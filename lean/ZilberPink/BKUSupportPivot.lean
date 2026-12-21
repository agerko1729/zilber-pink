import ZilberPink.BKUSupportReturn

/-! The local coefficients of a projected tangent line. -/

namespace ZilberPink.Fuchsian.Realization

open Filter Coordinates AffineLine Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {A : ℂ → Mat r} {V : Variation (model P) r}
    (R : Realization V A) (x : Space P) (E : Mat r)

theorem projected_ratio (hn : R.projected x E (coord x) ∉ parabolicSpace V.label 1)
    {S : Mat r} (hS : S ∈ R.projectedSymmetries x E) :
    ∃ u : ℂ → ℂ, AnalyticAt ℂ u (coord x) ∧
      ∀ᶠ t in 𝓝 (coord x), R.conjugation x S t - u t • R.projected x E t ∈ parabolicSpace V.label 1 := by
  let L := LinearMap.toContinuousLinearMap (lowerCoordinates V.label 1)
  have ha : L (R.projected x E (coord x)) ≠ 0 := fun he => hn ((lowerCoordinates_eq_zero_iff V.label 1 _ (by simp)).mp he)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
  change L (R.projected x E (coord x)) i ≠ 0 at hi
  let f := fun t => L (R.conjugation x S t) i
  let g := fun t => L (R.projected x E t) i
  have hf : AnalyticAt ℂ f (coord x) :=
    analyticAt_pi_iff.mp ((L.analyticAt _).comp (R.analytic_conjugation x S)) i
  have hg : AnalyticAt ℂ g (coord x) :=
    analyticAt_pi_iff.mp ((L.analyticAt _).comp (R.analytic_projected x E)) i
  refine ⟨fun t => f t / g t,hf.div hg hi,?_⟩
  change ∀ᶠ t in 𝓝 (coord x), CurveSymmetry.minors V.label (R.C x t) (R.projected x E t) S = 0 at hS
  filter_upwards [hS,hg.continuousAt.eventually_ne hi] with t ht he
  apply (lowerCoordinates_eq_zero_iff V.label 1 _ (by simp)).mp
  rw [map_sub,map_smul,sub_eq_zero]
  funext j
  change L (R.conjugation x S t) j = f t / g t * L (R.projected x E t) j
  rw [div_mul_eq_mul_div,eq_div_iff he]
  exact sub_eq_zero.mp (congrFun ht (j,i))

theorem projected_rank_le_one (hf : FlatForm.Adapted R (fun _ => 1))
    (hn : R.projected x E (coord x) ∉ parabolicSpace V.label 1) :
    Filtered.rank (parabolicSpace V.label (V.H x x)) (R.projectedSymmetries x E) ≤ 1 := by
  let C := R.C x (coord x)
  let U := C⁻¹ * R.projected x E (coord x) * C
  have hd : IsUnit C.det := isUnit_iff_ne_zero.mpr (R.det x)
  apply filtered_rank_le_one_of_line (V.polarized _ _ (V.covers x)).basis (A := U)
  intro S hs
  obtain ⟨c,hc⟩ := CurveSymmetry.parabolic_of_zero V.label hn hs.self_of_nhds
  refine ⟨c,(hf.parabolic_iff x _).mp ?_⟩
  change C * (S - c • U) * C⁻¹ ∈ parabolicSpace V.label 1
  simpa only [U,mul_sub,sub_mul,mul_smul_comm,smul_mul_assoc,mul_assoc,
    mul_nonsing_inv_cancel_left _ _ hd,mul_nonsing_inv _ hd,mul_one] using hc

end
end ZilberPink.Fuchsian.Realization
