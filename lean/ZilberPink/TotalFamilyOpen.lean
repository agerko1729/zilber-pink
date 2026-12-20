import ZilberPink.TotalFamilyTest

/-! The obstruction test is open. Each central return admits a
joint analytic branch. Compactness of the unit sphere makes
the exclusion of nonzero endomorphisms uniform. -/

namespace ZilberPink.Fuchsian.TotalFamily

open Filter Set Coordinates Matrix Infinitesimal BoundaryFamily PathCover
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {r : ℕ}
  {H : BoundaryFamily.Data E r} {s : E} {F U W : E × ℂ → Mat r} {z : ℂ} {Γ : Subgroup (RationalChange r)}

variable {a : Fin r → ℤ} {B : E → Mat r}

theorem not_mem_near {m : ℤ} {X : Mat r} (h : AnalyticAt ℂ B s) (hd : (B s).det ≠ 0)
    (hX : X ∉ endFiltration a (B s) m) :
    ∀ᶠ u in 𝓝 (s,X), u.2 ∉ endFiltration a (B u.1) m := by
  rw [mem_endFiltration_iff hd] at hX
  push Not at hX
  obtain ⟨i,j,hij,hn⟩ := hX
  have hi : ContinuousAt (fun y : E × Mat r => (B y.1)⁻¹ * y.2 * B y.1) (s,X) :=
    (((analytic_inv_family h hd).continuousAt.comp_of_eq (continuousAt_fst (p:=(s,X))) rfl).mul (continuousAt_snd (p:=(s,X)))).mul
      (h.continuousAt.comp_of_eq (continuousAt_fst (p:=(s,X))) rfl)
  have hc : ContinuousAt (fun y : E × Mat r => (sandwich (B y.1)⁻¹ (B y.1) y.2) i j) (s,X) :=
    (LogDegree.entry i j).continuous.continuousAt.comp hi
  have hz : ∀ᶠ t in 𝓝 s, (B t).det ≠ 0 := (continuous_id.matrix_det.continuousAt.comp h.continuousAt).eventually_ne hd
  filter_upwards [hc.eventually_ne hn,(continuous_fst.tendsto (s,X)).eventually hz] with u hu hz h
  exact hu ((mem_endFiltration_iff hz m _).mp h _ _ hij)

theorem Test.near (h : Test H F a s) (hr : H.Regular s)
    (hf : AnalyticAt ℂ F (s,H.x)) (hd : (F (s,H.x)).det ≠ 0) : ∀ᶠ y in 𝓝 s, Test H F a y := by
  let B := fun y => (H.L y)⁻¹ * F (y,H.x)
  have ht : AnalyticAt ℂ (fun y => (y,H.x)) s := analyticAt_id.prod analyticAt_const
  have hB : AnalyticAt ℂ B s := (analytic_inv_family hr.mark hr.det).fun_mul (hf.comp_of_eq ht rfl)
  have hD : (B s).det ≠ 0 := det_flat hr.det hd
  have hh : ∀ᶠ y in 𝓝 s, ∀ X ∈ Metric.sphere (0 : Mat r) 1,
      (∀ M, H.reaches y H.x M → Commute ((H.L y)⁻¹ * M) X) → X ∉ endFiltration a (B y) 1 := by
    apply (isCompact_sphere _ _).eventually_forall_of_forall_eventually
    intro X hX
    have hn : X ≠ 0 := by intro h;subst X;simp at hX
    by_cases hM : ∀ M, H.reaches s H.x M → Commute ((H.L s)⁻¹ * M) X
    · exact (not_mem_near hB hD (fun e => hn (h X hM e))).mono fun _ h _ => h
    push Not at hM
    obtain ⟨M,hM,hm⟩ := hM
    obtain ⟨U,hU,h₀,hu⟩ := hr.branch hM
    let K := fun y => (H.L y)⁻¹ * U (y,H.x)
    have hK : AnalyticAt ℂ K s := (analytic_inv_family hr.mark hr.det).fun_mul (hU.comp_of_eq ht rfl)
    have hc : ContinuousAt (fun u : E × Mat r => K u.1 * u.2 - u.2 * K u.1) (s,X) :=
      ((hK.continuousAt.comp_of_eq (continuousAt_fst (p:=(s,X))) rfl).mul (continuousAt_snd (p:=(s,X)))).sub
        ((continuousAt_snd (p:=(s,X))).mul (hK.continuousAt.comp_of_eq (continuousAt_fst (p:=(s,X))) rfl))
    have he : K s * X - X * K s ≠ 0 := sub_ne_zero.mpr (by simpa [K,h₀,Commute,SemiconjBy] using hm)
    filter_upwards [hc.eventually_ne he,(continuous_fst.tendsto (s,X)).eventually (ht.continuousAt.eventually hu)] with u hu hv h
    exact (hu (sub_eq_zero.mpr (h _ hv).eq)).elim
  have hk : ∀ᶠ y in 𝓝 s, (B y).det ≠ 0 := (continuous_id.matrix_det.continuousAt.comp hB.continuousAt).eventually_ne hD
  filter_upwards [hh,hk] with y hy hk X hm hX
  by_contra hn
  let c : ℂ := (‖X‖:ℂ)⁻¹
  have hc : c • X ∈ Metric.sphere (0 : Mat r) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul]
    simp [c,norm_ne_zero_iff.mpr hn]
  apply hy _ hc _ (mem_scale hk hX c)
  intro M hM
  exact (hm M hM).smul_right c

end
end ZilberPink.Fuchsian.TotalFamily
