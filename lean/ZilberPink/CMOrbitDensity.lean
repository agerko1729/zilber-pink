import ZilberPink.CMOrbitVelocity
import ZilberPink.RealConnectedGroup

/-!
# Local factorization through rational limits

Take one approximable curve for each vector of a real Lie basis.
Multiply the curves and correct the missing velocities by one
exponential in the grading centralizer. This gives local
coordinates on the real group.
-/

namespace ZilberPink.Coordinates.RationalOrbit

open Filter Set Module NormedSpace
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {G : Set (Mat r)} {w : ℤ} {a : Fin r → ℤ}
    {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}

private theorem real_exp_chart (hG : RationalGroup G) :
    ∃ L : Mat r → realLieSpace hG, AnalyticAt ℝ L 1 ∧ L 1 = 0 ∧
      ∀ᶠ T in 𝓝 1, T ∈ realIdentityGroup G → exp (L T).val = T := by
  let I := ContinuousLinearEquiv.refl ℂ (Mat r)
  have hd : HasStrictFDerivAt exp I.toContinuousLinearMap 0 := hasStrictFDerivAt_exp_zero
  let c := WeilHarmonic.conjugateMatrix r
  have hc : Tendsto c (𝓝 0) (𝓝 0) := by simpa only [map_zero] using c.continuous.tendsto 0
  have hr : ∀ᶠ X in 𝓝 (0 : Mat r), c (exp X) = exp X → c X = X := by
    filter_upwards [hd.eventually_left_inverse, hc.eventually hd.eventually_left_inverse] with X hx hy he
    have h : exp (c X) = exp X := by
      change exp X.conjTranspose.transpose = _
      rw [Matrix.exp_transpose, Matrix.exp_conjTranspose]
      exact he
    exact hy.symm.trans ((congrArg (hd.localInverse exp I 0) h).trans hx)
  obtain ⟨K, hK, h₀, he⟩ := hG.exists_local_exp
  let S := realLieSpace hG
  obtain ⟨p, hp⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  let P := LinearMap.toContinuousLinearMap p
  let f := (lieSpace hG).subtypeL ∘ K
  have hf : AnalyticAt ℝ f 1 := (((lieSpace hG).subtypeL.analyticAt _).comp hK).restrictScalars
  have hz : f 1 = 0 := by simp [f, h₀]
  refine ⟨P ∘ f, (P.analyticAt _).comp hf, by simp [hz], ?_⟩
  filter_upwards [he, (hz ▸ hf.continuousAt.tendsto).eventually hr] with T ht hr hT
  have hh : exp (f T) = T := ht (realIdentityGroup_subset hT)
  have hx : f T ∈ S := ⟨(K T).property, hr (by rw [hh]; exact (JoinedIn.target_mem hT).2)⟩
  have hy : P (f T) = ⟨f T, hx⟩ := DFunLike.congr_fun hp ⟨f T, hx⟩
  rw [Function.comp_apply, hy, hh]

private theorem exists_coordinates (hG : RationalGroup G) (hB : Polarized w a Q B)
    (hT : hodgeTorus w a B ⊆ G) (hQ : G ⊆ similitudeGroup Q) :
    let S := realLieSpace hG
    ∃ F : S → Mat r, F 0 = 1 ∧ AnalyticAt ℝ F 0 ∧ HasFDerivAt F S.subtypeL 0 ∧
      ∀ᶠ x in 𝓝 0, ∃ A ∈ limits G, ∃ C ∈ realIdentityGroup G, Commute (grade w a B) C ∧ F x = A * C := by
  classical
  let S := realLieSpace hG
  let b := finBasis ℝ S
  let n := finrank ℝ S
  choose X hX Y hY hc he using fun i : Fin n => decompose hG hB hT hQ (b i)
  choose f hf af df ef using hX
  let L (i : Fin n) := LinearMap.toContinuousLinearMap (b.coord i)
  let M := fun i => (L i).smulRight (X i)
  let N := ∑ i, (L i).smulRight (Y i)
  have hN (x : S) : N x = ∑ i, L i x • Y i := by simp [N]
  have hM : Finset.univ.sum M + N = S.subtypeL := by
    apply ContinuousLinearMap.ext
    intro x
    have hk (y : S) : (Finset.univ.sum M) y = ∑ i, L i y • X i := by simp [M]
    change (Finset.univ.sum M) x + N x = _
    simp only [hk, hN, ←Finset.sum_add_distrib, ←smul_add, he]
    have h := congrArg S.subtype (b.sum_repr x)
    rw [map_sum] at h
    simp only [map_smul] at h
    exact h
  let g := fun (l : List (Fin n)) (x : S) => (l.map fun i => f i (L i x)).prod
  have hg (l : List (Fin n)) : g l 0 = 1 ∧ AnalyticAt ℝ (g l) 0 ∧
      HasFDerivAt (g l) (l.map M).sum 0 ∧ ∀ᶠ x in 𝓝 0, g l x ∈ limits G := by
    induction l with
    | nil => exact ⟨rfl, analyticAt_const, hasFDerivAt_const _ _, Eventually.of_forall fun _ => one_mem hG⟩
    | cons i l ih =>
      let j := f i ∘ L i
      have hj : j 0 = 1 := by simp [j, hf]
      have aj : AnalyticAt ℝ j 0 := ((map_zero (L i)).symm ▸ af i).comp ((L i).analyticAt _)
      have dj : HasFDerivAt j (M i) 0 :=
        ((map_zero (L i)).symm ▸ (df i).hasFDerivAt).comp 0 (L i).hasFDerivAt
      have ej : ∀ᶠ x in 𝓝 0, j x ∈ limits G :=
        ((L i).continuous.tendsto 0).eventually ((map_zero (L i)).symm ▸ ef i)
      have h : g (i::l) = fun x => j x * g l x := rfl
      rw [h, List.map_cons, List.sum_cons]
      refine ⟨by simp [hj, ih.1], aj.fun_mul ih.2.1, ?_, (ej.and ih.2.2.2).mono fun _ h => mul_mem hG h.1 h.2⟩
      simpa only [hj, ih.1, MulOpposite.op_one, one_smul, add_comm] using dj.fun_mul' ih.2.2.1
  obtain ⟨h₁, ha, hd, hm⟩ := hg Finset.univ.toList
  rw [Finset.sum_map_toList] at hd
  have hn : HasFDerivAt (exp ∘ N) N 0 := by
    have h : HasFDerivAt exp (1 : Mat r →L[ℝ] Mat r) (N 0) := by rw [map_zero]; exact hasFDerivAt_exp_zero
    exact h.comp _ N.hasFDerivAt
  refine ⟨fun x => g Finset.univ.toList x * exp (N x), by simp [h₁],
    ha.fun_mul ((exp_analytic _).comp (N.analyticAt _)), ?_, ?_⟩
  · have h := hd.fun_mul' hn
    simp only [h₁, Function.comp_apply, map_zero, exp_zero, MulOpposite.op_one, one_smul] at h
    rw [add_comm] at h
    exact hM ▸ h
  filter_upwards [hm] with x hx
  have hy : N x ∈ S := by rw [hN]; exact S.sum_mem fun i _ => S.smul_mem _ (hY i)
  have hk : Commute (grade w a B) (N x) := by
    rw [hN]
    exact Commute.sum_right _ _ _ (fun i _ => (hc i).smul_right _)
  exact ⟨_, hx, _, hG.exp_mem_realIdentityGroup hy, hk.exp_right, rfl⟩

/-- A small real group element is a product of a rational limit
and a real group element commuting with the Hodge grading. -/
theorem eventually_factor (hG : RationalGroup G) (hB : Polarized w a Q B)
    (hT : hodgeTorus w a B ⊆ G) (hQ : G ⊆ similitudeGroup Q) :
    ∀ᶠ T in 𝓝 1, T ∈ realIdentityGroup G →
      ∃ A ∈ limits G, ∃ C ∈ realIdentityGroup G, Commute (grade w a B) C ∧ T = A * C := by
  let S := realLieSpace hG
  obtain ⟨L, ha, h₀, he⟩ := real_exp_chart hG
  obtain ⟨F, h₁, hF, hd, hf⟩ := exists_coordinates hG hB hT hQ
  let g := L ∘ F
  have ag : AnalyticAt ℝ g 0 := (h₁.symm ▸ ha).comp hF
  have hz : g 0 = 0 := by simp [g, h₁, h₀]
  have hh : (fun x => exp (g x).val) =ᶠ[𝓝 0] F := by
    filter_upwards [hf, (h₁ ▸ hF.continuousAt.tendsto).eventually he] with x hx he
    obtain ⟨A, hA, C, hC, _, heq⟩ := hx
    exact he (heq.symm ▸ hG.mul_mem_realIdentityGroup hA.1 hC)
  have hD : fderiv ℝ g 0 = 1 := by
    have h : HasFDerivAt exp (1 : Mat r →L[ℝ] Mat r) ((S.subtypeL ∘ g) 0) := by
      rw [Function.comp_apply, hz, map_zero]; exact hasFDerivAt_exp_zero
    have hj := h.comp 0 (S.subtypeL.hasFDerivAt.comp 0 ag.differentiableAt.hasFDerivAt)
    have heq := (hj.congr_of_eventuallyEq hh.symm).unique hd
    exact ContinuousLinearMap.ext fun x => Subtype.ext (DFunLike.congr_fun heq x)
  have hr : (fderiv ℝ g 0).toLinearMap.range = ⊤ := by
    rw [hD]; exact LinearMap.range_eq_top.mpr Function.surjective_id
  have ht : Filter.map g (𝓝 0) = 𝓝 0 :=
    (ag.hasStrictFDerivAt.map_nhds_eq_of_surj hr).trans (congrArg nhds hz)
  have h : ∀ᶠ x : S in 𝓝 0, ∃ A ∈ limits G, ∃ C ∈ realIdentityGroup G,
      Commute (grade w a B) C ∧ exp x.val = A * C := by
    rw [←ht, eventually_map]
    filter_upwards [hh, hf] with x hx h
    rw [hx]; exact h
  filter_upwards [he, (h₀ ▸ ha.continuousAt.tendsto).eventually h] with T he ht hT
  rwa [he hT] at ht

/-! ## Propagation along the real identity component -/

private theorem inv_mem (hG : RationalGroup G) {A : Mat r} (hA : A ∈ limits G) :
    A⁻¹ ∈ limits G := by
  have hi : ContinuousAt Inv.inv A := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ (hG.det_ne (realIdentityGroup_subset hA.1))
  refine ⟨hG.inv_mem_realIdentityGroup hA.1, closure_mono ?_ (mem_closure_image hi hA.2)⟩
  rintro _ ⟨_, ⟨h, e, rfl⟩, rfl⟩
  exact ⟨hG.inv_mem_realIdentityGroup h, e⁻¹, (Matrix.inv_eq_right_inv e.lv).symm⟩

private theorem step_of_commute (hb : B.det ≠ 0) {C : Mat r}
    (hc : C.det ≠ 0) (he : Commute (grade w a B) C) (p : ℤ) :
    step a (C * B) p = step a B p := by
  have h := EndHodge.parabolic_of_commute_grade hb _ he.symm.eq
  symm
  apply BoundaryPositivity.same_steps hb (by rw [Matrix.det_mul]; exact mul_ne_zero hc hb)
  intro i
  change (C * B).col i ∈ step a B (a i)
  exact h _ _ (piece_le_step le_rfl (column_in_piece a B i))

private theorem eventually_same_flag (hG : RationalGroup G) (hB : Polarized w a Q B)
    (hT : hodgeTorus w a B ⊆ G) (hQ : G ⊆ similitudeGroup Q) (U : realIdentityGroup G) :
    ∀ᶠ V in 𝓝 U, ∃ A ∈ limits G, ∀ p, step a (V.val * B) p = step a (A * (U.val * B)) p := by
  let S := realIdentityGroup G
  have hu := isUnit_iff_ne_zero.mpr (hG.det_ne (realIdentityGroup_subset U.property))
  let f := fun V : S => V.val * U.val⁻¹
  have ht : Tendsto f (𝓝 U) (𝓝 1) := by
    rw [←U.val.mul_nonsing_inv hu]
    exact (continuous_subtype_val.mul continuous_const).tendsto U
  have hb := hB.of_real_similitude_group hQ U.property
  have hh := eventually_factor hG hb (torus_translate hG hB.basis hT (realIdentityGroup_subset U.property)) hQ
  filter_upwards [ht.eventually hh] with V hv
  obtain ⟨A, hA, C, hC, hc, he⟩ := hv (hG.mul_mem_realIdentityGroup V.property (hG.inv_mem_realIdentityGroup U.property))
  have heq : V.val * B = A * (C * (U.val * B)) := by
    rw [←mul_assoc A, ←he, show f V = V.val * U.val⁻¹ from rfl,
      mul_assoc, U.val.nonsing_inv_mul_cancel_left _ hu]
  have h (p) : step a (V.val * B) p = step a (A * (U.val * B)) p := by
    rw [heq, step_mul_congr A (step_of_commute hb.basis (hG.det_ne (realIdentityGroup_subset hC)) hc p)]
  exact ⟨A, hA, h⟩

private theorem propagate {E : Type} [TopologicalSpace E] {S : Set E}
    (h : IsPreconnected S) {P : S → Prop} (hl : IsLocallyConstant P) (x y : S) (hx : P x) : P y := by
  letI : PreconnectedSpace S := isPreconnected_iff_preconnectedSpace.mp h
  exact (hl.apply_eq_of_isPreconnected isPreconnected_univ (mem_univ x) (mem_univ y)).mp hx

private theorem same_flag (hG : RationalGroup G) (hB : Polarized w a Q B)
    (hT : hodgeTorus w a B ⊆ G) (hQ : G ⊆ similitudeGroup Q)
    {T : Mat r} (hT' : T ∈ realIdentityGroup G) :
    ∃ A ∈ limits G, ∀ p, step a (T * B) p = step a (A * B) p := by
  let S := realIdentityGroup G
  let P := fun U : S => ∃ A ∈ limits G, ∀ p, step a (U.val * B) p = step a (A * B) p
  have hmove (U V : S) (A : Mat r) (hA : A ∈ limits G)
      (h : ∀ p, step a (V.val * B) p = step a (A * (U.val * B)) p) (hu : P U) : P V := by
    obtain ⟨D, hD, he⟩ := hu
    exact ⟨A * D, mul_mem hG hA hD, fun p => by rw [mul_assoc, h, step_mul_congr A (he p)]⟩
  have hl : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_eventually_eq P).mpr
    intro U
    filter_upwards [eventually_same_flag hG hB hT hQ U] with V hv
    obtain ⟨A, hA, h⟩ := hv
    refine propext ⟨hmove V U A⁻¹ (inv_mem hG hA) ?_, hmove U V A hA h⟩
    intro p
    rw [step_mul_congr A⁻¹ (h p), A.nonsing_inv_mul_cancel_left _
      (isUnit_iff_ne_zero.mpr (hG.det_ne (realIdentityGroup_subset hA.1)))]
  have h₁ : P ⟨1, hG.one_mem_realIdentityGroup⟩ := ⟨1, one_mem hG, fun _ => rfl⟩
  exact propagate hG.isPathConnected_realIdentityGroup.isConnected.isPreconnected hl
    ⟨1, hG.one_mem_realIdentityGroup⟩ ⟨T, hT'⟩ h₁

/-- On the entire identity component, approximation by rational
group elements is possible up to a grading centralizer factor. -/
theorem factor (hG : RationalGroup G) (hB : Polarized w a Q B)
    (hT : hodgeTorus w a B ⊆ G) (hQ : G ⊆ similitudeGroup Q)
    {T : Mat r} (ht : T ∈ realIdentityGroup G) :
    ∃ A ∈ limits G, ∃ C ∈ realIdentityGroup G, Commute (grade w a B) C ∧ T = A * C := by
  obtain ⟨A, hA, he⟩ := same_flag hG hB hT hQ ht
  have hu := isUnit_iff_ne_zero.mpr (hG.det_ne (realIdentityGroup_subset hA.1))
  have hc := hG.mul_mem_realIdentityGroup (hG.inv_mem_realIdentityGroup hA.1) ht
  refine ⟨A, hA, A⁻¹ * T, hc, CMGeneric.real_parabolic_commutes hB (JoinedIn.target_mem hc).2 ?_,
    (A.mul_nonsing_inv_cancel_left _ hu).symm⟩
  intro p v hv
  have h : step a ((A⁻¹ * T) * B) p = step a B p := by
    rw [mul_assoc, step_mul_congr A⁻¹ (he p), A.nonsing_inv_mul_cancel_left _ hu]
  rw [←h, show step a ((A⁻¹ * T) * B) p = (A⁻¹ * T).mulVec '' step a B p from columnSpace_mul ..]
  exact ⟨v, hv, rfl⟩

/-- The rational orbit is classically dense in the real identity
orbit of a polarized flag. Frames are compared by their filtration. -/
theorem dense_flags (hG : RationalGroup G) (hB : Polarized w a Q B)
    (hT : hodgeTorus w a B ⊆ G) (hQ : G ⊆ similitudeGroup Q) :
    orbitFrames a (realIdentityGroup G) B ⊆
      closure {D ∈ orbitFrames a (realIdentityGroup G) B |
        ∃ e : RationalChange r, e.l ∈ realIdentityGroup G ∧ ∀ p, step a (e.l * B) p = step a D p} := by
  rintro D ⟨hd, T, ht, he⟩
  obtain ⟨A, hA, ha⟩ := same_flag hG hB hT hQ ht
  have hu := isUnit_iff_ne_zero.mpr (hG.det_ne (realIdentityGroup_subset hA.1))
  let f := fun E : Mat r => E * (A⁻¹ * D)
  have h₀ : f A = D := A.mul_nonsing_inv_cancel_left _ hu
  rw [←h₀]
  refine map_mem_closure (continuous_id.mul continuous_const : Continuous f) hA.2 ?_
  rintro _ ⟨h, e, rfl⟩
  have hm := hG.mul_mem_realIdentityGroup h (hG.inv_mem_realIdentityGroup hA.1)
  have hn : (f e.l).det ≠ 0 := by
    rw [show f e.l = (e.l * A⁻¹) * D from (mul_assoc ..).symm, Matrix.det_mul]
    exact mul_ne_zero (hG.det_ne (realIdentityGroup_subset hm)) hd
  have hp (p) : step a (f e.l) p = step a (e.l * B) p := by
    apply step_mul_congr
    rw [step_mul_congr A⁻¹ ((he p).trans (ha p)), A.nonsing_inv_mul_cancel_left _ hu]
  exact ⟨⟨hn, e.l, h, hp⟩, e, h, fun p => (hp p).symm⟩

end
end ZilberPink.Coordinates.RationalOrbit
