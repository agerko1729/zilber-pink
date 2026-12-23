import ZilberPink.Recenter.Equations
import ZilberPink.GroupRigidityBracket

/-!
# The action of monodromy on Hodge determinant lines
-/

/-!
## Transport of the local linear span of a Hodge determinant line
-/

namespace ZilberPink.Coordinates.HodgeMinors
open Filter Set Plucker Matrix unitInterval ComplexGerms
open scoped Topology
noncomputable section
variable {r k d : ℕ} {e : Rows r k} {q : ℤ} {a : Fin r → ℤ}
local notation "T" => Rows r k → ℂ

theorem analytic_wedge_frame (e : Rows r k) {A : Vec d → Mat r} {z : Vec d}
    (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) z) :
    AnalyticAt ℂ (fun t => wedge e (A t)) z := by
  rw [show (fun t => wedge e (A t)) = (fun t => (power k (A t)).mulVec (wedge e 1))
    from funext fun _ => wedge_eq _ _]
  refine analyticAt_pi_iff.mpr fun s => Finset.analyticAt_fun_sum _ fun u _ => ?_
  exact (Finset.analyticAt_fun_prod _ fun j _ => ha (s j) (u j)).fun_mul analyticAt_const

private theorem Select.wedge_mem (he : Select a q e) (K : Submodule ℂ T) {B C : Mat r}
    (hb : B.det ≠ 0) (hc : C.det ≠ 0) (h : step a B q = step a C q) :
    wedge e B ∈ K ↔ wedge e C ∈ K := by
  obtain ⟨t, ht, hh⟩ := he.proportional hc hb h.subset
  rw [hh, K.smul_mem_iff ht]

private theorem zeros_wedge (K : Submodule ℂ T) {A : Vec d → Mat r}
    (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) :
    ZerosAt {t | wedge e (A t) ∈ K} 0 := by
  classical
  obtain ⟨N, hn⟩ := K.exists_isCompl
  let P := LinearMap.toContinuousLinearMap (N.projection K hn.symm)
  let f := fun i t => P (wedge e (A t)) i
  have hf := (P.analyticAt _).comp (analytic_wedge_frame e ha)
  refine ⟨Finset.univ.image f, ?_, Eventually.of_forall fun t => ?_⟩
  · rintro _ hu
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
    exact analyticAt_pi_iff.mp hf i
  simp only [Finset.forall_mem_image, Finset.mem_univ, true_implies]
  exact (Submodule.projection_apply_eq_zero_iff hn.symm).symm.trans funext_iff

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {x y i j : X}

/-- The flat subspace contains the determinant line on a neighborhood
of x, in the marking over the patch i. -/
def supports (e : Rows r k) (i x : X) (K : Submodule ℂ T) : Prop :=
  ∀ᶠ y in 𝓝 (M.point x), wedge e (V.H i (M.value y)) ∈ K

private theorem near_supports (he : Select V.label q e) (K : Submodule ℂ T)
    (hi : x ∈ V.patch i) (L : M.LocalPlot univ x d) :
    ∀ᶠ y in 𝓝 (M.point x), supports V e i (M.value y) K ↔ supports V e i x K := by
  by_cases hx : supports V e i x K
  · exact (eventually_eventually_nhds.mpr hx).mono fun _ hy => iff_of_true hy hx
  suffices hh : ¬ ∃ᶠ y in 𝓝 (M.point x), supports V e i (M.value y) K from
    (not_frequently.mp hh).mono fun _ hy => iff_of_false hy hx
  intro hf
  obtain ⟨m, g, B, h₀, ho, hc, ha, hB⟩ := V.flagAnalyticAt_plot L hi
  have ht : Tendsto g (𝓝 0) (𝓝 (M.point x)) := h₀ ▸ hc.self_of_nhds.tendsto
  let S := {t | wedge e (V.H i (M.value (g t))) ∈ K}
  have heq : ∀ᶠ t in 𝓝 0, t ∈ S ↔ wedge e (B t) ∈ K := by
    filter_upwards [hB, ht.eventually ((M.eventually_point_iff x _).mpr (V.openPatch i x hi))] with t hb hp
    exact he.wedge_mem K (V.polarized i _ hp).basis hb.1 (hb.2 q).symm
  obtain ⟨F, hF, heF⟩ := zeros_wedge (e := e) K ha
  have hz : ZerosAt S 0 := ⟨F, hF, (heq.and heF).mono fun _ h => h.1.trans h.2⟩
  have hh : ∃ᶠ t in 𝓝 0, supports V e i (M.value (g t)) K := hf.filter_mono ho
  have hs : (0 : Vec m) ∈ closure (interior S) :=
    mem_closure_iff_frequently.mpr ((hh.and_eventually hc).mono fun _ h =>
      mem_interior_iff_mem_nhds.mpr (h.2.tendsto.eventually h.1))
  exact hx (ho (mem_interior_iff_mem_nhds.mp (hz.mem_interior_of_closure_interior hs)))

private theorem transfer_supports (he : Select V.label q e) (K : Submodule ℂ T)
    (hi : x ∈ V.patch i) (hj : x ∈ V.patch j) :
    supports V e i x K ↔ supports V e j x (K.comap (power k (V.transition hi hj).l).mulVecLin) := by
  apply eventually_congr
  apply (M.eventually_point_iff x _).mpr
  apply (((V.openPatch i x hi).and (V.openPatch j x hj)).and (V.locallyConstant i j x hi hj)).mono
  rintro y ⟨⟨hy, hz⟩, h⟩
  have ht : V.transition hy hz = V.transition hi hj :=
    RationalChange.eq_of_left_eq (congrArg (fun A => A.map (Int.castRingHom ℂ)) h)
  rw [← ht]
  let A := (V.transition hy hz).l
  change wedge e (V.H i y) ∈ K ↔ (power k A).mulVec (wedge e (V.H j y)) ∈ K
  rw [← wedge_mul]
  apply he.wedge_mem K (V.polarized _ _ hy).basis
  · rw [det_mul]
    exact mul_ne_zero (V.transition hy hz).det_left_ne_zero (V.polarized _ _ hz).basis
  rw [FlagJets.Recenter.step_mul, V.transition_step hy hz]

variable [IrreducibleSpace X] (hs : M.Smooth)
include hs

/-- Pulling back a test by inverse transport gives the equivalent
test in the marking at the other end of the path. -/
theorem supports_along (he : Select V.label q e) (K : Submodule ℂ T)
    (γ : Path (M.point x) (M.point y)) :
    supports V e x x K ↔ supports V e y y (K.comap (power k (V.transportChange γ).v).mulVecLin) := by
  let b := fun t : I => M.value (γ t)
  let F := fun t => K.comap (power k (V.transportAlong γ t).v).mulVecLin
  let P := fun t => supports V e (b t) (b t) (F t)
  have hl : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_eventually_eq P).mpr
    intro t
    obtain ⟨L⟩ := hs.2.exists_local_plot (b t)
    have hn := near_supports V he (F t) (V.covers (b t)) L
    filter_upwards [V.transportAlong_near γ t, (γ.continuous.tendsto t).eventually hn] with u hu hy
    obtain ⟨hp, hc⟩ := hu
    let R := V.transition hp (V.covers (b u))
    have hd : (V.transportAlong γ t).v * R.l = (V.transportAlong γ u).v := by
      rw [← hc]
      change ((V.transportAlong γ u).v * R.v) * R.l = _
      rw [mul_assoc, R.vl, mul_one]
    have hF : (F t).comap (power k R.l).mulVecLin = F u := by
      ext v
      change (power k _).mulVec ((power k _).mulVec v) ∈ K ↔ (power k _).mulVec v ∈ K
      rw [mulVec_mulVec, ← power_mul, hd]
    have hg := transfer_supports V he (F t) hp (V.covers (b u))
    rw [hF] at hg
    exact propext (hg.symm.trans hy)
  have h := hl.apply_eq_of_preconnectedSpace 0 1
  have h₀ : (V.transportAlong γ 0).v = 1 := by
    simp [Variation.transportAlong_zero, RationalChange.ofLattice, LinearMap.toMatrix'_id]
  have hF : F 0 = K := by
    ext v
    change (power k _).mulVec v ∈ K ↔ _
    rw [h₀, power_one, one_mulVec]
  simp only [P, b, Path.source, Path.target, ProjectiveModel.value_point, hF] at h
  unfold F at h
  rw [Variation.transportAlong_one] at h
  exact iff_of_eq h

private theorem loop_preserves (he : Select V.label q e) {K : Submodule ℂ T}
    (hK : IsLeast {L | supports V e x x L} K) (γ : Path (M.point x) (M.point x)) :
    MapsTo (power k (V.transportChange γ).l).mulVec K K := by
  let A := V.transportChange γ
  let L := K.comap (power k A.l).mulVecLin
  have h : L.comap (power k A.v).mulVecLin = K := by
    ext v
    change (power k _).mulVec ((power k _).mulVec v) ∈ K ↔ _
    rw [mulVec_mulVec, ← power_mul, A.lv, power_one, one_mulVec]
  have ht := supports_along V hs he L γ
  rw [h] at ht
  exact hK.2 (ht.mpr hK.1)

/-- The stabilizer of a linear space in the tensor representation
is cut out in GL by polynomial equations. -/
theorem monodromy_preserves (he : Select V.label q e) {K : Submodule ℂ T}
    (hK : IsLeast {L | supports V e x x L} K) {A : Mat r}
    (hA : A ∈ V.algebraicMonodromy x) : MapsTo (power k A).mulVec K K := by
  intro v hv
  obtain ⟨N, hn⟩ := K.exists_isCompl
  let P := N.projection K hn.symm
  let D := LinearMap.toMatrix' P
  apply (Submodule.projection_apply_eq_zero_iff hn.symm).mp
  funext i
  let f : MatrixWords.Pol r := ∑ s, MvPolynomial.C (D i s) *
    ∑ t, (∏ j, MvPolynomial.X (s j, t j)) * MvPolynomial.C (v t)
  have hf (B : Mat r) : MatrixWords.eval B f = P ((power k B).mulVec v) i := by
    change _ = ((N.projection K hn.symm) _) _
    rw [← LinearMap.toMatrix'_mulVec]
    simp only [MatrixWords.eval, f, map_sum, map_mul, map_prod, MvPolynomial.eval_X,
      MvPolynomial.eval_C, mulVec, dotProduct, power]
    rfl
  change P ((power k A).mulVec v) i = 0
  rw [← hf]
  apply hA.2
  rintro B ⟨_, ⟨γ, rfl⟩, rfl⟩
  change MatrixWords.eval (V.transportChange γ).l f = 0
  rw [hf]
  have hh := loop_preserves V hs he hK γ hv
  exact congrFun ((Submodule.projection_apply_eq_zero_iff hn.symm).mpr hh) i

end
end ZilberPink.Coordinates.HodgeMinors

/-!
## Infinitesimal action on the span of a determinant line
-/

namespace ZilberPink.Coordinates.HodgeMinors
open Filter Set Plucker Matrix
open scoped Topology
noncomputable section
variable {r k : ℕ} {e : Rows r k} {q : ℤ} {a : Fin r → ℤ}
local notation "T" => Rows r k → ℂ

/-- Infinitesimal tensor action in ordered tuple coordinates. -/
def action (k : ℕ) (A : Mat r) : Matrix (Rows r k) (Rows r k) ℂ := fun s t =>
  ∑ i, (∏ j ∈ Finset.univ.erase i, (1 : Mat r) (s j) (t j)) * A (s i) (t i)

theorem action_add (A B : Mat r) : action k (A+B) = action k A + action k B := by
  ext s t
  simp only [action, Matrix.add_apply, mul_add, Finset.sum_add_distrib]

theorem action_smul (c : ℂ) (A : Mat r) : action k (c • A) = c • action k A := by
  ext s t
  simp only [action, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem action_map (σ : ℂ ≃+* ℂ) (A : Mat r) : action k (A.map σ) = (action k A).map σ := by
  ext s t
  simp only [action, Matrix.map_apply, map_sum, map_mul, map_prod, one_apply, apply_ite σ,
    map_one, map_zero]

theorem power_deriv {F : ℂ → Mat r} {B : Mat r} (h₀ : F 0 = 1)
    (hd : ∀ i j, HasDerivAt (fun z => F z i j) (B i j) 0) (v : T) :
    HasDerivAt (fun z => (power k (F z)).mulVec v) ((action k B).mulVec v) 0 := by
  refine hasDerivAt_pi.mpr fun s => HasDerivAt.fun_sum fun t _ => ?_
  have hh := HasDerivAt.fun_finsetProd (u := Finset.univ) fun i _ => hd (s i) (t i)
  rw [h₀] at hh
  exact hh.mul_const (v t)

private def arc (A : Mat r) (t : ℂ) : Mat r := 1 + t • A

private theorem derivative (A : Mat r) (v : T) :
    HasDerivAt (fun z => (power k (arc A z)).mulVec v) ((action k A).mulVec v) 0 := by
  apply power_deriv (by simp [arc])
  intro i j
  simpa only [one_mul, arc, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using
    ((hasDerivAt_id' (0 : ℂ)).mul_const (A i j)).const_add ((1 : Mat r) i j)

theorem action_intertwines {A B C : Mat r} (he : B*C = C*A) :
    action k B * power k C = power k C * action k A := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  let L := LinearMap.toContinuousLinearMap (power k C).mulVecLin
  have hd := L.hasFDerivAt.comp_hasDerivAt 0 (derivative A v)
  apply (derivative B ((power k C).mulVec v)).unique
  apply hd.congr_of_eventuallyEq
  refine Eventually.of_forall fun t => ?_
  change (power k _).mulVec ((power k C).mulVec v) = (power k C).mulVec ((power k _).mulVec v)
  rw [mulVec_mulVec, mulVec_mulVec, ← power_mul, ← power_mul,
    show arc B t * C = C * arc A t by simp [arc, add_mul, mul_add, he]]

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {x : X}

theorem lie_preserves (hs : M.Smooth) (he : Select V.label q e) {K : Submodule ℂ T}
    (hK : IsLeast {L | supports V e x x L} K) {A : Mat r}
    (hA : A ∈ lie (V.algebraicMonodromy x)) : MapsTo (action k A).mulVec K K := by
  intro v hv
  obtain ⟨F, h₀, hF, hd⟩ := hA
  obtain ⟨N, hn⟩ := K.exists_isCompl
  let P := LinearMap.toContinuousLinearMap (N.projection K hn.symm)
  have ht := power_deriv h₀ (B := A)
    (fun i j => (hd i j).2 ▸ (hd i j).1.differentiableAt.hasDerivAt) v
  have ha := P.hasFDerivAt.comp_hasDerivAt 0 ht
  have hz : (fun z => P ((power k (F z)).mulVec v)) =ᶠ[𝓝 0] fun _ => 0 :=
    hF.mono fun _ h => (Submodule.projection_apply_eq_zero_iff hn.symm).mpr
      (monodromy_preserves V hs he hK h hv)
  exact (Submodule.projection_apply_eq_zero_iff hn.symm).mp
    ((ha.congr_of_eventuallyEq hz.symm).unique (hasDerivAt_const _ _))

private theorem det_row (j : Fin k) (v : Vec k) :
    ((1 : Mat k).updateRow j v).det = v j := by
  have h : (∑ i, v i • (1 : Mat k) i) = v := by
    funext l
    simp [one_apply]
  simpa only [h, det_one, smul_eq_mul, mul_one] using det_updateRow_sum (1 : Mat k) j v

/-- The derivative at the standard coordinate plane, read off from
the minor with one row replaced, is the corresponding off-block entry. -/
private theorem Select.off_block (he : Select a q e) (A : Mat r) {i : Fin r}
    (hi : a i < q) (j : Fin k) :
    (action k A).mulVec (wedge e 1) (Function.update e j i) = A i (e j) := by
  let s := Function.update e j i
  let v : Vec k := fun l => A i (e l)
  let B := fun t => ((arc A t).submatrix e e).updateRow j v
  have hB : B 0 = (1 : Mat k).updateRow j v := by
    have hh : (arc A 0).submatrix e e = 1 := by
      ext u w
      simp [arc, one_apply, he.injective.eq_iff]
    unfold B
    rw [hh]
  have h (t : ℂ) : (power k (arc A t)).mulVec (wedge e 1) s = t * (B t).det := by
    rw [← wedge_eq]
    change ((arc A t).submatrix s e).det = _
    have h' : (arc A t).submatrix s e = ((arc A t).submatrix e e).updateRow j (t • v) := by
      ext u w
      have hn : i ≠ e w := fun h => hi.not_ge ((he.range i).mp ⟨w, h.symm⟩)
      by_cases h : u = j <;> simp [s, h, updateRow_apply, arc, v, hn]
    rw [h', det_updateRow_smul]
  have ha (u w) : AnalyticAt ℂ (fun t => B t u w) 0 := by
    by_cases hu : u = j
    · simpa [B, hu] using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => v w) 0)
    simp only [B, updateRow_apply, if_neg hu, submatrix_apply, arc, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul]
    exact analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  have hd : AnalyticAt ℂ (fun t => (B t).det) 0 := by
    simp only [det_apply']
    exact Finset.analyticAt_fun_sum _ fun _ _ => analyticAt_const.fun_mul
      (Finset.analyticAt_fun_prod _ fun _ _ => ha _ _)
  have hh := (hasDerivAt_id' (0 : ℂ)).mul hd.differentiableAt.hasDerivAt
  have hu := (hasDerivAt_pi.mp (derivative A (wedge e 1)) s).unique
    (hh.congr_of_eventuallyEq (Eventually.of_forall h))
  simpa only [hB, det_row, one_mul, zero_mul, add_zero] using hu

/-- Vanishing of the infinitesimal action on a determinant line
forces the corresponding filtration step to be preserved. -/
theorem Select.lower_zero (he : Select a q e) {A B : Mat r} (hb : B.det ≠ 0)
    (hz : (action k A).mulVec (wedge e B) = 0) {i j : Fin r} (hi : a i < q) (hj : q ≤ a j) :
    (B⁻¹ * A * B) i j = 0 := by
  let C := B⁻¹ * A * B
  have ht : C * B⁻¹ = B⁻¹ * A := by
    unfold C
    rw [mul_assoc, B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hb), mul_one]
  have hh : (action k C).mulVec (wedge e 1) = 0 := by
    rw [← B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hb), wedge_mul, mulVec_mulVec,
      action_intertwines ht, ← mulVec_mulVec, hz, mulVec_zero]
  obtain ⟨l, rfl⟩ := (he.range j).mpr hj
  exact (he.off_block C hi l).symm.trans (congrFun hh _)

variable {hs : M.Smooth} {z : X} {V} (D : V.MonodromySplit hs z)
local notation "U" => D.moving.variation
local notation "J" => D.E.adjointMap ℂ

private theorem adjoint_transport {y : X} (γ : Path (M.point x) (M.point y)) (v : Vec D.s) :
    ((U).transportChange γ).act (J v) = J (((U).transportChange γ).l.mulVec v) := by
  let R := (U).transportChange γ
  have h : R.l ∈ D.E.bracketGroup := ⟨R.det_left_ne_zero, D.transport_preserves_bracket γ⟩
  rw [GroupRigidity.adjoint_conjugate D.E h, inv_eq_right_inv R.lv]
  rfl

theorem adjoint_at (x : X) (v : Vec D.s) : J v ∈ lie ((U).algebraicMonodromy x) := by
  letI := M.pathConnected_points
  let γ := PathConnectedSpace.somePath (M.point z) (M.point x)
  let R := (U).transportChange γ
  have h := R.maps_lie ((U).transport_maps_algebraicMonodromy γ)
    (D.adjointMap_mem_monodromyLie (R.v.mulVec v))
  rwa [adjoint_transport, mulVec_mulVec, R.lv, one_mulVec] at h

end
end ZilberPink.Coordinates.HodgeMinors
