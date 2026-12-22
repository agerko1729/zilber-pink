import ZilberPink.ExpProduct
import ZilberPink.PointBounds.PeriodFrames
import ZilberPink.TRGenericGroup

/-!
# Rank of the orbit in grading coordinates

Use exponential coordinates on an arbitrary rational group. No
Hodge torus need belong to the group. An orbit direction with
zero derivative in grading coordinates preserves the central flag.
-/

namespace ZilberPink.Coordinates.FlagGerm

open Filter Set Module
open scoped Topology
noncomputable section

variable {r d : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r} {G : Set (Mat r)}

open scoped Matrix.Norms.Frobenius in
private theorem orbit_plot (hG : RationalGroup G) :
    ∃ (m : ℕ) (A : Vec m → Mat r), A 0 = 1 ∧ (∀ t, A t ∈ G) ∧
      (∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) ∧ (tangentMap A).range = lieSpace hG := by
  let H := lieSpace hG
  let e := (finBasis ℂ H).equivFun
  let D := LinearMap.toContinuousLinearMap (H.subtype.comp e.symm.toLinearMap)
  let A := fun t => NormedSpace.exp (D t)
  have ha : AnalyticAt ℂ A 0 := (NormedSpace.exp_analytic _).comp (D.analyticAt _)
  refine ⟨_,A,by simp [A],fun t => hG.exp_mem (e.symm t).property,fun i j => ?_,?_⟩
  · exact ((LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)).analyticAt _).comp ha
  rw [show tangentMap A = D.toLinearMap from RationalGroup.tangentMap_exp_linear D]
  change (H.subtype.comp e.symm.toLinearMap).range = H
  rw [LinearMap.range_comp,LinearMap.range_eq_top.mpr e.symm.surjective,Submodule.map_top,
    Submodule.range_subtype]

open scoped Matrix.Norms.Elementwise
variable {F : Vec d → Mat r}

private theorem tangent_const (B : Mat r) (v : Vec d) :
    tangent (fun _ : Vec d => B) v = 0 := by ext; simp [tangent]

private theorem tangent_eq (hf : AnalyticAt ℂ F 0) (v : Vec d) :
    tangent F v = fderiv ℂ F 0 v := by
  ext i j
  let L := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℂ ℂ i j)
  exact DFunLike.congr_fun (L.hasFDerivAt.comp 0 hf.differentiableAt.hasFDerivAt).fderiv v

private theorem grading_kernel (hF : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0)
    (hb : (F 0).det ≠ 0) (v : Vec d)
    (hv : tangent (fun t => grade w a (F t)) v = 0) :
    frameDerivative F v ∈ parabolicSpace a (F 0) := by
  let b : Fin r → ℂ := fun i => ((2*a i - w : ℤ) : ℂ)
  let D := Matrix.diagonal b
  let g := fun t => grade w a (F t)
  have ha : ∀ i j, AnalyticAt ℂ (fun t => g t i j) 0 :=
    analytic_mul_frame (analytic_mul_frame hF (fun _ _ => analyticAt_const)) (analytic_inverse_frame hF hb)
  have he : (fun t => g t * F t) =ᶠ[𝓝 0] (fun t => F t * D) := by
    filter_upwards [(analytic_det_frame hF).continuousAt.eventually_ne hb] with t ht
    change F t * D * (F t)⁻¹ * F t = _
    rw [mul_assoc,(F t).nonsing_inv_mul (isUnit_iff_ne_zero.mpr ht),mul_one]
  have ht := tangent_congr_frame he v
  rw [tangent_mul_frame ha hF, tangent_mul_frame (B := fun _ => D) hF (fun _ _ => analyticAt_const),
    hv,tangent_const,zero_mul,mul_zero,zero_add,add_zero] at ht
  have hu := isUnit_iff_ne_zero.mpr hb
  have hEq : D * ((F 0)⁻¹*tangent F v) = ((F 0)⁻¹*tangent F v)*D := by
    change F 0 * D * (F 0)⁻¹ * tangent F v = _ at ht
    simpa only [mul_assoc,Matrix.nonsing_inv_mul_cancel_left _ _ hu] using
      congrArg (fun A => (F 0)⁻¹ * A) ht
  apply (lowerCoordinates_eq_zero_iff a _ _ hu).mp
  funext ij
  obtain ⟨⟨i,j⟩,hij⟩ := ij
  have hij' : a i < a j := (Finset.mem_filter.mp hij).2
  have hn : b i ≠ b j := by
    unfold b
    exact_mod_cast (show 2*a i-w ≠ 2*a j-w by omega)
  change ((F 0)⁻¹ * frameDerivative F v * F 0) i j = 0
  rw [frameDerivative_apply,mul_assoc,Matrix.nonsing_inv_mul_cancel_right _ _ hu]
  have h := congrFun (congrFun hEq i) j
  rw [show D = Matrix.diagonal b from rfl,Matrix.mul_diagonal,Matrix.diagonal_mul,mul_comm (b i)] at h
  exact by_contra fun hz => hn (mul_left_cancel₀ hz h)

private theorem analytic_grade (hF : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0)
    (hd : (F 0).det ≠ 0) : AnalyticAt ℂ (fun t => grade w a (F t)) 0 := by
  have h : ∀ i j, AnalyticAt ℂ (fun t => grade w a (F t) i j) 0 :=
    analytic_mul_frame (analytic_mul_frame hF (fun _ _ => analyticAt_const)) (analytic_inverse_frame hF hd)
  exact AnalyticAt.pi fun i => AnalyticAt.pi (h i)

private theorem stationary_tangent (hg : AnalyticAt ℂ F 0) (C : Mat r) (v : Vec d)
    (hv : fderiv ℂ (fun t => F t - C) 0 v = 0) : tangent F v = 0 := by
  rw [tangent_eq hg]
  have he : fderiv ℂ (fun t => F t - C) 0 = fderiv ℂ F 0 :=
    (hg.differentiableAt.hasFDerivAt.sub_const C).fderiv
  exact (DFunLike.congr_fun he v).symm.trans hv

private theorem zero_lower (hb : B.det ≠ 0) (X Y : Mat r)
    (hX : X ∈ parabolicSpace a B) (hY : X - Y ∈ parabolicSpace a B) :
    lowerCoordinates a B Y = 0 := by
  have hh := (parabolicSpace a B).sub_mem hX hY
  rw [sub_sub_cancel] at hh
  exact (lowerCoordinates_eq_zero_iff a B Y (isUnit_iff_ne_zero.mpr hb)).mpr hh

private theorem coordinate_kernel {A : Vec d → Mat r} (hb : B.det ≠ 0)
    (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) (ha₀ : A 0 = 1)
    (hF : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0) (hF₀ : F 0 = B)
    (he : ∀ᶠ t in 𝓝 0, ∀ i j, a i < a j → ((A t * B)⁻¹ * F t) i j = 0) :
    let ψ := fun t => grade w a (F t) - grade w a B
    AnalyticAt ℂ ψ 0 ∧
      ∀ v, fderiv ℂ ψ 0 v = 0 → lowerCoordinates a B (tangent A v) = 0 := by
  subst B
  have hg := analytic_grade (w := w) (a := a) hF hb
  refine ⟨hg.sub analyticAt_const, fun v hv => ?_⟩
  have hz := stationary_tangent hg (grade w a (F 0)) v hv
  exact zero_lower hb (frameDerivative F v) (tangent A v)
    (grading_kernel (w := w) (a := a) hF hb v hz)
    (frameDerivative_sub_mem_parabolic (a := a) hF hb ha ha₀ he v)

private theorem slice_kernel {A : Vec d → Mat r} (hb : B.det ≠ 0)
    (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) (ha₀ : A 0 = 1) :
    let ψ := fun t => difference w a B (A t * B)
    AnalyticAt ℂ ψ 0 ∧
      ∀ v, fderiv ℂ ψ 0 v = 0 → lowerCoordinates a B (tangent A v) = 0 := by
  let E := fun t => A t * B
  let C := fun t => LowerGauge.sliceCoordinates a B (E t)
  let F := fun t => B * C t
  have hE : AnalyticAt ℂ E 0 := AnalyticAt.pi fun i =>
    AnalyticAt.pi (analytic_mul_frame (B := fun _ => B) ha (fun _ _ => analyticAt_const) i)
  have hE₀ : E 0 = B := by simp [E,ha₀]
  have hC : AnalyticAt ℂ C 0 := (LowerGauge.analytic_sliceCoordinates a hb).comp_of_eq hE hE₀
  have hF : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0 :=
    analytic_mul_frame (fun _ _ => analyticAt_const)
      (fun i j => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hC i) j)
  have hF₀ : F 0 = B := by simp [F,C,hE₀,LowerGauge.sliceCoordinates_self a hb]
  apply coordinate_kernel (F := F) (a := a) (w := w) hb ha ha₀ hF hF₀
  have ht : Tendsto E (𝓝 0) (𝓝 B) := hE₀ ▸ hE.continuousAt.tendsto
  filter_upwards [ht.eventually (LowerGauge.eventually_sliceCoordinates a hb),
    ht.eventually (continuous_id.matrix_det.continuousAt.eventually_ne hb)] with t hp hdt i j hij
  exact (mem_step_iff a (E t) (isUnit_iff_ne_zero.mpr hdt) _ _).mp
    ((hp.2.2 _).subset (column_mem_step a (F t) j)) i hij.not_ge

private theorem coordinates {k : ℕ} (U : Submodule ℂ (Mat r)) (hk : k ≤ finrank ℂ U) :
    ∃ L : Mat r →ₗ[ℂ] Vec k, U.map L = ⊤ := by
  classical
  let e := (finBasis ℂ U).equivFun
  let j := Fin.castLEEmb hk
  let P : Vec (finrank ℂ U) →ₗ[ℂ] Vec k := LinearMap.pi fun i => LinearMap.proj (j i)
  let L := P.comp (e.toLinearMap.comp U.subtype.leftInverse)
  refine ⟨L,top_unique fun y _ => ?_⟩
  let z := Function.extend j y (fun _ => 0)
  refine ⟨(e.symm z).val,(e.symm z).property,?_⟩
  change P (e (U.subtype.leftInverse (U.subtype (e.symm z)))) = y
  rw [LinearMap.leftInverse_apply_of_inj U.ker_subtype,e.apply_symm_apply]
  exact funext fun i => j.injective.extend_apply y (fun _ => 0) i

/-- Any number of coordinates up to the flag rank can be chosen
so their values fill a neighborhood as the group acts on the frame. -/
theorem open_orbit_coordinates {k : ℕ} (w : ℤ) (hG : RationalGroup G) (hb : B.det ≠ 0)
    (hk : (k : ℤ) ≤ Filtered.rank (parabolicSpace a B) (lieSpace hG)) :
    ∃ L : Mat r →ₗ[ℂ] Vec k, ∀ f : Vec k → Prop,
      (∀ᶠ D in 𝓝 B, (∃ T ∈ G, D = T*B) → f (L (difference w a B D))) → ∀ᶠ v in 𝓝 0, f v := by
  obtain ⟨m,A,h₀,hA,ha,hr⟩ := orbit_plot hG
  let ψ := fun t => difference w a B (A t * B)
  let U := (fderiv ℂ ψ 0).toLinearMap
  let V := (lowerCoordinates a B).comp (tangentMap A)
  obtain ⟨hψ,hker⟩ := slice_kernel (a := a) (w := w) hb ha h₀
  change AnalyticAt ℂ ψ 0 at hψ
  have hu : U.ker ≤ V.ker := by
    intro v hv
    exact hker v hv
  have hdim : k ≤ finrank ℂ U.range := by
    have h₁ := Submodule.finrank_mono hu
    have h₂ := U.finrank_range_add_finrank_ker
    have h₃ := V.finrank_range_add_finrank_ker
    rw [rank_eq_finrank_lowerCoordinates a hb,←hr,←LinearMap.range_comp] at hk
    change (k : ℤ) ≤ finrank ℂ V.range at hk
    omega
  obtain ⟨L,hL⟩ := coordinates U.range hdim
  refine ⟨L,fun f hf => ?_⟩
  let T := LinearMap.toContinuousLinearMap L
  have hd := T.hasStrictFDerivAt.comp 0 hψ.hasStrictFDerivAt
  have htop : (T.comp (fderiv ℂ ψ 0)).toLinearMap.range = ⊤ := by
    change (L.comp U).range = ⊤
    rw [LinearMap.range_comp,hL]
  have hz : T (ψ 0) = 0 := by simp [ψ,h₀,difference,LowerGauge.sliceCoordinates_self a hb]
  rw [←hz,← hd.map_nhds_eq_of_surj htop,eventually_map]
  have ht : AnalyticAt ℂ (fun t => A t * B) 0 := AnalyticAt.pi fun i =>
    AnalyticAt.pi (analytic_mul_frame (B := fun _ => B) ha (fun _ _ => analyticAt_const) i)
  have ht' : Tendsto (fun t => A t * B) (𝓝 0) (𝓝 B) := by simpa [h₀] using ht.continuousAt.tendsto
  exact (ht'.eventually hf).mono fun t he => he ⟨A t,hA t,rfl⟩

end
end ZilberPink.Coordinates.FlagGerm

/-!
# Algebraically independent period coordinates

On a smooth irreducible base, any number of coordinates up to
the dimension of the algebraic monodromy orbit can be chosen
algebraically independent over the complex numbers. The center
can have a strictly smaller Mumford–Tate group than the generic one.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set FlagGerm Module
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r d k : ℕ} {M : ProjectiveModel X n} {V : Variation M r}
    {x z : X} {hs : M.Smooth} {R : Vec d → Mat r}

private theorem vanishes_monodromy (hs : M.Smooth)
    {p : Poly r} (hp : V.FrameGerm p x 1 x) {T : Mat r} (ht : T ∈ V.algebraicMonodromy x) :
    eval p (T * V.H x x) = 0 := by
  have hb := (V.polarized x x (V.covers x)).basis
  have hf : FrameRegular (fun A : Mat r => eval p (A*V.H x x)) := by
    apply FrameRegular.eval_polynomial
    intro ij
    exact FrameRegular.sum Finset.univ fun l =>
      (FrameRegular.entry ij.1 l).mul (FrameRegular.const (V.H x x l ij.2))
  refine hf.zero_of_mem_closure (S := RationalChange.l '' (V.monodromyGroup x : Set (RationalChange r)))
    (by rintro _ ⟨e,_,rfl⟩; exact e.det_left_ne_zero) ?_ ht
  rintro _ ⟨e,he,rfl⟩
  obtain ⟨γ,hγ⟩ := (V.monodromyGroup x).inv_mem he
  have hh := ProjectiveModel.Near.self (V.frameGerm_loop p hs γ hp)
  rw [hγ,← RationalChange.inv_l,inv_inv] at hh
  have hdet : (e.l * V.H x x).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero e.det_left_ne_zero hb
  exact hh _ hdet (fun _ => rfl)

private theorem analytic_grading_plot {w : ℤ} {a : Fin r → ℤ} {B : Mat r}
    (hb : B.det ≠ 0) (ha : AnalyticAt ℂ R 0) (h₀ : R 0 = 1) (L : Mat r →ₗ[ℂ] Vec k) :
    AnalyticAt ℂ (fun t => L (grade w a (B * (R t)⁻¹) - grade w a B)) 0 := by
  let F := fun t => B * (R t)⁻¹
  have hf : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0 :=
    analytic_mul_frame (A := fun _ => B) (fun _ _ => analyticAt_const)
      (analytic_inverse_frame (fun i j => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp ha i) j)
        (by simp [h₀]))
  have hd : (F 0).det ≠ 0 := by simpa [F,h₀] using hb
  have hg : ∀ i j, AnalyticAt ℂ (fun t => grade w a (F t) i j) 0 :=
    analytic_mul_frame (analytic_mul_frame hf (fun _ _ => analyticAt_const)) (analytic_inverse_frame hf hd)
  have hh : AnalyticAt ℂ (fun t => grade w a (F t) - grade w a B) 0 :=
    AnalyticAt.pi fun i => AnalyticAt.pi fun j => (hg i j).sub analyticAt_const
  exact ((LinearMap.toContinuousLinearMap L).analyticAt _).comp hh

/-- Choose any number of independent coordinates up to the moving
orbit rank. The assertion is about a local parametrization of the
whole base. -/
theorem exists_independent_moving_plot (V : Variation M r) (hs : M.Smooth)
    (P : M.LocalPlot univ x d)
    (hk : (k : ℤ) ≤ Filtered.rank (parabolicSpace V.label (V.H x x)) (lieSpace (V.rational_algebraicMonodromy x))) :
    let B := V.H x x
    ∃ (R : Vec d → Mat r) (L : Mat r →ₗ[ℂ] Vec k),
      AnalyticAt ℂ R 0 ∧ R 0 = 1 ∧
      (∀ᶠ t in 𝓝 0, (R t).det ≠ 0 ∧
        (∀ i j, V.label j ≤ V.label i → R t i j = (1 : Mat r) i j) ∧
        B * R t * B⁻¹ ∈ V.genericGroup x ∧
        ∀ l, step V.label (V.H x (P.g t)) l = step V.label (B * (R t)⁻¹) l) ∧
      let f := fun t => L (grade V.weight V.label (B * (R t)⁻¹) - grade V.weight V.label B)
      AnalyticAt ℂ f 0 ∧ ∀ p : MvPolynomial (Fin k) ℂ,
        (∀ᶠ t in 𝓝 0, MvPolynomial.eval (f t) p = 0) → p = 0 := by
  have hp : P.g 0 ∈ V.patch x := P.center.symm ▸ V.covers x
  have hn := (V.exists_genericGroup_near hs (V.openPatch x x (V.covers x))).1
  have hn' : M.Near (P.g 0) (fun t => hodgeTorus V.weight V.label (V.H x t) ⊆ V.genericGroup x) := by
    rw [P.center]
    unfold GroupGerm at hn
    exact hn.mono fun t ht => (torus_le_pointGroup _ _ _).trans (ht (mem_univ t)).2
  let G := V.rational_genericGroup hs x
  obtain ⟨R,ha,h₀,hr⟩ := V.exists_plot_gauge P.plot hp G (P.plot.eventually_of_near hn')
  rw [P.center] at hr
  have ha' : AnalyticAt ℂ R 0 := AnalyticAt.pi fun i => AnalyticAt.pi (ha i)
  have hb := (V.polarized x x (V.covers x)).basis
  obtain ⟨L,hL⟩ := open_orbit_coordinates V.weight (V.rational_algebraicMonodromy x) hb hk
  refine ⟨R,L,ha',h₀,hr,analytic_grading_plot hb ha' h₀ L,fun p hp => ?_⟩
  obtain ⟨q,hq,hqp⟩ := V.numerator_germ P ha' h₀
    (hr.mono fun t ht => ⟨ht.1,ht.2.1,ht.2.2.2⟩) L p hp
  have hz : ∀ᶠ v in 𝓝 (0 : Vec k), MvPolynomial.eval v p = 0 := by
    apply hL
    filter_upwards [hqp] with D hD h
    obtain ⟨T,hT,rfl⟩ := h
    exact hD (vanishes_monodromy hs hq hT)
  have ha : AnalyticOnNhd ℂ (fun t : Vec k => MvPolynomial.eval t p) univ := fun t _ =>
    AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) _
  apply MvPolynomial.funext
  intro y
  simpa using ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (mem_univ 0) hz (mem_univ y)

end
end ZilberPink.Coordinates.Variation
