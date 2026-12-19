import ZilberPink.AAYRepresentative

/-!
# Computing the discrepancy rank on an entire implicit chart

The fixed matrix of polynomial one-forms works at every
nearby parameter of the prime chart. The polynomial
denominator and comparison frame are invertible there.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r
local notation "π" => FrameTuple.base n r
local notation "b" => L.g ∘ L.q ∘ π

open scoped Matrix.Norms.Frobenius

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}

private theorem patch_differential (p : Vec ν → Vec d) (B : Vec d → Vec n) {s : ℕ}
    {c : Vec s → Vec ν} {t : Vec s} (hc : AnalyticAt ℂ c t) (hp : AnalyticAt ℂ p (c t))
    (hB : AnalyticAt ℂ B (p (c t))) (he : (B ∘ p) ∘ c =ᶠ[𝓝 t] π ∘ c) (v : Vec s) :
    fderiv ℂ B (p (c t)) (fderiv ℂ p (c t) (fderiv ℂ c t v)) = π (fderiv ℂ c t v) := by
  let R := Locus.selectMap (Fin.castAdd (r*r) : Fin n → Fin ν)
  change (B ∘ p) ∘ c =ᶠ[𝓝 t] R ∘ c at he
  have hd := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ (hB.comp hp).differentiableAt hc.differentiableAt,
    fderiv_comp _ R.differentiableAt hc.differentiableAt,R.fderiv,
    fderiv_comp _ hB.differentiableAt hp.differentiableAt] at hd
  exact DFunLike.congr_fun hd v

theorem Representative.chart_factor {D : V.ArithmeticPatch L} (P : D.Representative I u g y z)
    (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x))) :
    ∃ A : ℕ → Matrix (Fin (r*r)) (Fin ν) (JetRing ν), LowMatrix I u A ∧
      ∀ᶠ a in (I : Filter ℕ), ∀ᶠ t in 𝓝 0,
        let C := P.N.chart a
        ∃ R : Mat r →L[ℂ] Vec (r*r), Function.Injective R ∧ ∀ v,
          R (fderiv ℂ (D.marking ∘ C.c) t v) = ((A a).map (eval (C.c t))).mulVec (fderiv ℂ C.c t v) := by
  obtain ⟨A,B,hA,_,h⟩ := D.polynomial_connection
  refine ⟨fun _ => A,lowMatrix_of_entries hu.2 (fun i j => lowHeight_const hu.2 (hA i j)),?_⟩
  let p := parameter (r := r) (L := L)
  let F := M.chart L.j ∘ L.g
  have hp : Tendsto p (𝓝 (D.graph x)) (𝓝 0) := D.parameter_zero ▸ D.parameter_analytic.continuousAt.tendsto
  have hF : AnalyticAt ℂ F 0 := L.plot.analytic_chart L.chart.self_of_nhds
  have hf := D.near_marking_differential.and (h.and (D.near_marking_mul.and
    (D.marking_analytic.eventually_analyticAt.and (D.parameter_analytic.eventually_analyticAt.and (hp.eventually hF.eventually_analyticAt)))))
  filter_upwards [P.N.system.zero,D.residue_represents hM hu hy P.close P.gap P.N,
    (P.limit hu hy).eventually hf.eventually_nhds] with a hn hr hf
  let C := P.N.chart a
  have ht : Tendsto C.c (𝓝 0) (𝓝 (z a)) := by simpa only [C.center] using C.analytic.continuousAt.tendsto
  have he : (F ∘ p) ∘ C.c =ᶠ[𝓝 0] π ∘ C.c :=
    ((ht.eventually hr).and (C.eventually_locus hn)).mono fun _ h => h.1 h.2
  filter_upwards [ht.eventually hf,C.analytic.eventually_analyticAt,he.eventuallyEq_nhds] with t hf hc he
  obtain ⟨hv,hA,hM,hm,hp,hF⟩ := hf
  obtain ⟨hne,hA⟩ := hA he.eq_of_nhds
  let T := D.comparisonFrame (C.c t)
  let R := eval (C.c t) B • (framePack r).toContinuousLinearMap.comp (ContinuousLinearMap.mul ℂ (Mat r) T)
  have hR (U) : R U = eval (C.c t) B • framePack r (T * U) := rfl
  refine ⟨R,fun U V h => ?_,fun v => ?_⟩
  · have h := (hR U).symm.trans (h.trans (hR V))
    have h' := (framePack r).injective (smul_right_injective _ hne h)
    have hne : IsUnit T.det := isUnit_iff_ne_zero.mpr hM.1
    exact (Matrix.nonsing_inv_mul_cancel_left _ _ hne).symm.trans
      ((congrArg (T⁻¹ * ·) h').trans (Matrix.nonsing_inv_mul_cancel_left _ _ hne))
  · have hd : fderiv ℂ (D.marking ∘ C.c) t = (fderiv ℂ D.marking (C.c t)).comp (fderiv ℂ C.c t) :=
      fderiv_comp _ hm.differentiableAt hc.differentiableAt
    change R (fderiv ℂ (D.marking ∘ C.c) t v) = (A.map (eval (C.c t))).mulVec (fderiv ℂ C.c t v)
    rw [hd,ContinuousLinearMap.comp_apply,hR,hA,Matrix.smul_mulVec]
    exact congrArg (eval (C.c t) B • ·) (hv _ (patch_differential p F hc hp hF he v))


end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
