import ZilberPink.BKUTorusNorm
import ZilberPink.PlaneBranchGerm
import ZilberPink.PlaneBranchModel
import ZilberPink.Recenter.Conic

/-!
# Projective rationality from infinitesimal monodromy
-/

/-!
## Continuation of a single step of a filtered comparison

Along a path in a smooth model, the condition that a flat
complex matrix carries one chosen step into another continues
in the two markings.
-/

namespace ZilberPink.Coordinates.Descent
open Set Filter Matrix ComplexGerms unitInterval
open scoped Topology
noncomputable section

variable {A : ModelObj} {r : ℕ} (V W : Variation A.M r) (q : ℤ)
    {x y : A.X} {E F : Mat r}

def StepMatch (E : Mat r) (i x : A.X) : Prop :=
  A.M.Near x (fun y => MapsTo E.mulVec (step V.label (V.H i y) q) (step W.label (W.H i y) q))

private theorem maps_iff_entries {a b : Fin r → ℤ} {D C : Mat r} (hC : C.det ≠ 0) :
    MapsTo E.mulVec (step a D q) (step b C q) ↔
      ∀ i j, b i < q → q ≤ a j → (C⁻¹ * (E * D)) i j = 0 := by
  have hu := isUnit_iff_ne_zero.mpr hC
  constructor
  · intro h i j hi hj
    have hv : D.mulVec (Pi.single j 1) ∈ step a D q :=
      ⟨_, fun k hk => by have hn : k ≠ j := fun e => hk (e.symm ▸ hj); simp [hn], rfl⟩
    have hz := (mem_step_iff _ _ hu _ _).mp (h hv) i hi.not_ge
    rwa [mulVec_mulVec, mulVec_mulVec, mul_assoc, mulVec_single_one, col_apply] at hz
  rintro h v ⟨u, hu', rfl⟩
  refine (mem_step_iff _ _ hu _ _).mpr fun i hi => ?_
  rw [mulVec_mulVec, mulVec_mulVec, mul_assoc]
  change ∑ j, (C⁻¹ * (E * D)) i j * u j = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : q ≤ a j
  · rw [h i j (lt_of_not_ge hi) hj, zero_mul]
  rw [hu' j hj, mul_zero]

private theorem near_stepMatch (E : Mat r) :
    A.M.Near x (fun y => StepMatch (A := A) V W q E x y ↔ StepMatch (A := A) V W q E x x) := by
  let S := fun y => MapsTo E.mulVec (step V.label (V.H x y) q) (step W.label (W.H x y) q)
  change A.M.Near x (fun y => A.M.Near y S ↔ A.M.Near x S)
  by_cases h : A.M.Near x S
  · exact h.near.mono fun _ hy => iff_of_true hy h
  obtain ⟨L⟩ := A.smooth.2.exists_local_plot x
  obtain ⟨D, hD⟩ := V.transversality x _ L.g L.plot (L.plot.eventually_of_near (L.center.symm ▸ V.openPatch x x (V.covers x)))
  obtain ⟨C, hC⟩ := W.transversality x _ L.g L.plot (L.plot.eventually_of_near (L.center.symm ▸ W.openPatch x x (W.covers x)))
  let Pair := {ij : Fin r × Fin r // W.label ij.1 < q ∧ q ≤ V.label ij.2}
  let f := fun (ij : Pair) t => ((C t)⁻¹ * (E * D t)) ij.val.1 ij.val.2
  let T := {t | S (L.g t)}
  have hz : ZerosAt T 0 := by
    classical
    refine ⟨Finset.univ.image f, ?_, ?_⟩
    · rintro _ hu
      obtain ⟨ij,_,rfl⟩ := Finset.mem_image.mp hu
      exact analytic_mul_frame (analytic_inverse_frame hC.analytic hC.flags.self_of_nhds.1)
        (analytic_mul_frame (A := fun _ => E) (fun _ _ => analyticAt_const) hD.analytic) _ _
    filter_upwards [hD.flags, hC.flags] with t ht hu
    simp only [Finset.forall_mem_image,Finset.mem_univ,true_implies]
    change MapsTo E.mulVec (step _ _ q) (step _ _ q) ↔ ∀ ij : Pair, f ij t = 0
    simp only [Function.comp_apply] at ht hu
    rw [←ht.2 q, ←hu.2 q, maps_iff_entries q hu.1]
    exact ⟨fun hi j => hi _ _ j.property.1 j.property.2, fun hi j k hj hk => hi ⟨(j,k),hj,hk⟩⟩
  have hn : 0 ∉ closure (interior T) :=
    fun ht => h (L.near_of_eventually (mem_interior_iff_mem_nhds.mp (hz.mem_interior_of_closure_interior ht)))
  apply L.near_of_eventually
  filter_upwards [isClosed_closure.isOpen_compl.eventually_mem hn,L.plot.eventually_plot] with t ht hp
  refine iff_of_false (fun hh => ht (subset_closure (mem_interior_iff_mem_nhds.mpr ?_))) h
  have hd := hp.eventually_of_near (P := S) (by simpa only [add_zero] using hh)
  have hc : Tendsto (fun s => s - t) (𝓝 t) (𝓝 0) := by
    simpa only [id_eq,sub_self] using (continuous_id.sub (continuous_const (y := t))).tendsto t
  exact (hc.eventually hd).mono fun v hv => by simpa only [T,mem_setOf_eq,add_sub_cancel] using hv

private theorem step_near {i : A.X} (hi : x ∈ V.patch i) :
    A.M.Near x (fun z => (V.transition hi (V.covers x)).l.mulVec '' step V.label (V.H x z) q =
      step V.label (V.H i z) q) := by
  apply ((V.openPatch i x hi).and ((V.openPatch x x (V.covers x)).and (V.locallyConstant i x x hi (V.covers x)))).mono
  rintro y ⟨hy,hx,he⟩
  have eq : V.transition hy hx = V.transition hi (V.covers x) :=
    RationalChange.eq_of_left_eq (congrArg (fun A => A.map (Int.castRingHom ℂ)) he)
  rw [←eq]
  exact V.transition_step hy hx q

private theorem step_change {i : A.X} (hv : x ∈ V.patch i) (hw : x ∈ W.patch i)
    (he : (W.transition hw (W.covers x)).l * E = F * (V.transition hv (V.covers x)).l) :
    StepMatch (A := A) V W q E x x ↔ StepMatch (A := A) V W q F i x := by
  let T := W.transition hw (W.covers x)
  have hs := (step_near (A := A) V q hv).and (step_near (A := A) W q hw)
  constructor
  · intro h
    refine (hs.and h).mono fun y hy _ hu => ?_
    rw [←hy.1.1] at hu
    obtain ⟨v,hv',rfl⟩ := hu
    rw [mulVec_mulVec,←he,←mulVec_mulVec,←hy.1.2]
    exact mem_image_of_mem _ (hy.2 hv')
  intro h
  refine (hs.and h).mono fun y hy v hv' => ?_
  have hm := hy.2 (hy.1.1.le (mem_image_of_mem _ hv'))
  rw [mulVec_mulVec,←he,←mulVec_mulVec,←hy.1.2] at hm
  obtain ⟨u,hu,heq⟩ := hm
  have h' : u = E.mulVec v := by
    simpa only [mulVec_mulVec,←mul_assoc,T.vl,one_mulVec,one_mul] using congrArg T.v.mulVec
      (show T.l.mulVec u = T.l.mulVec (E.mulVec v) from heq)
  rwa [←h']

private theorem change_eq (a b u v : RationalChange r) :
    b.l * (v.l * E * u.v) = ((b.comp v).l * E * (a.comp u).v) * a.l := by
  change _ = (b.l * v.l * E * (u.v * a.v)) * a.l
  simp only [mul_assoc,a.vl,mul_one]

variable {V W q}

theorem StepMatch.along (h : StepMatch (A := A) V W q E x x) (γ : Path (A.M.point x) (A.M.point y)) :
    StepMatch (A := A) V W q ((W.transportChange γ).l * E * (V.transportChange γ).v) y y := by
  let a := fun t : I => A.M.value (γ t)
  let K := fun t => (W.transportAlong γ t).l * E * (V.transportAlong γ t).v
  let P := fun t => StepMatch (A := A) V W q (K t) (a t) (a t)
  have hl : IsLocallyConstant P := by
    refine (IsLocallyConstant.iff_eventually_eq P).mpr fun t => ?_
    have hh : ∀ᶠ z in 𝓝 (γ t), StepMatch (A := A) V W q (K t) (a t) (A.M.value z) ↔ P t :=
      (A.M.eventually_point_iff (a t) _).mpr (near_stepMatch (A := A) V W q (K t))
    filter_upwards [V.transportAlong_near γ t, W.transportAlong_near γ t,
      (γ.continuous.tendsto t).eventually hh] with u hu hv he
    obtain ⟨hu,hu'⟩ := hu
    obtain ⟨hv,hv'⟩ := hv
    refine propext ((step_change (A := A) V W q (F := K t) (E := K u) hu hv ?_).trans he)
    unfold K
    rw [←hu',←hv']
    exact change_eq _ _ _ _
  have h₀ : K 0 = E := by simp [K, RationalChange.ofLattice, LinearMap.toMatrix'_id]
  have h₁ : K 1 = (W.transportChange γ).l * E * (V.transportChange γ).v := by simp [K]
  have he := hl.apply_eq_of_preconnectedSpace 0 1
  simp only [P,a,Path.source,Path.target,ProjectiveModel.value_point,h₀,h₁] at he
  exact he.mp h

end
end ZilberPink.Coordinates.Descent

/-!
## Projective rationality after projection

The space of flat comparisons of a filtration step is invariant
under joint monodromy. Projecting this space to a line yields
infinitesimal identities even if loops permute the summands.
-/

namespace ZilberPink.Coordinates.Descent
open Matrix Set MatrixWords HodgeSum
noncomputable section

variable {A : ModelObj} {r s : ℕ} (V W : Variation A.M r) (hw : V.weight = W.weight)
    {q : ℤ} {z : A.X}

private def matchSpace (q : ℤ) (z : A.X) : Submodule ℂ (Mat r) where
  carrier := {L | StepMatch (A := A) V W q L z z}
  zero_mem' := (V.openPatch z z (V.covers z)).mono fun y _ v _ => by
    rw [zero_mulVec]
    exact (stepSpace W.label (W.H z y) q).zero_mem
  add_mem' hf hg := (hf.and hg).mono fun y h v hv => by
    rw [add_mulVec]
    exact (stepSpace W.label (W.H z y) q).add_mem (h.1 hv) (h.2 hv)
  smul_mem' c _ hf := hf.mono fun y h v hv => by
    rw [smul_mulVec]
    exact (stepSpace W.label (W.H z y) q).smul_mem c (h hv)

variable {V W hw}

theorem StepMatch.joint_lie {L X Y : Mat r} (h : StepMatch (A := A) V W q L z z)
    (hj : block X Y ∈ lie ((V.directSum W hw).algebraicMonodromy z)) :
    StepMatch (A := A) V W q (Y * L - L * X) z z := by
  let D := V.directSum W hw
  let R := (matchSpace (A := A) V W q z).map (homMap r)
  have hR : D.algebraicMonodromy z ⊆ normalizer R := by
    intro T ht
    refine ⟨ht.1,?_⟩
    rintro _ ⟨U,hU,rfl⟩
    have hd : ∀ B ∈ RationalChange.l '' (D.monodromyGroup z : Set (RationalChange (r+r))), B.det ≠ 0 := by
      rintro _ ⟨e,_,rfl⟩
      exact e.det_left_ne_zero
    refine Submodule.span_le.mpr ?_ (affine_mem_span (conjugate_mem_affine hd (homBlock U) ht))
    rintro _ ⟨_,⟨_,⟨γ,rfl⟩,rfl⟩,rfl⟩
    dsimp only
    rw [show (D.transportChange γ).l = _ from V.directSum_transport W hw γ,
      block_inv (V.transportChange γ).det_left_ne_zero (W.transportChange γ).det_left_ne_zero,
      block_mul_homBlock,homBlock_mul_block,inv_eq_right_inv (V.transportChange γ).lv]
    exact ⟨_,StepMatch.along hU γ,rfl⟩
  have hh := commutator_mem_of_normalizes hR hj (show homBlock L ∈ R from ⟨L,h,rfl⟩)
  rw [block_mul_homBlock,homBlock_mul_block] at hh
  change homMap r (Y * L) - homMap r (L * X) ∈ R at hh
  rw [←map_sub] at hh
  obtain ⟨U,hU,he⟩ := hh
  rwa [homMap_injective he] at hU

variable (V W hw)

private theorem lift_first {X : Mat r} (hx : X ∈ lie (V.algebraicMonodromy z)) :
    ∃ Y : Mat r, block X Y ∈ lie ((V.directSum W hw).algebraicMonodromy z) := by
  let D := V.directSum W hw
  let P := projLeft r r
  have h : D.LoopMap V z P.l := by
    intro γ
    rw [show (D.transportChange γ).l = _ from V.directSum_transport W hw γ]
    exact P.l_eq (project_left _ _)
  obtain ⟨B,hB,hX⟩ := h.map_lie.ge hx
  obtain ⟨U,Y,rfl⟩ := V.directSum_generic_lie_block W hw z A.smooth (D.lie_algebraicMonodromy_le A.smooth z hB)
  have he : U = X := (P.l_eq (project_left U Y)).symm.trans hX
  exact ⟨Y,he ▸ hB⟩

private theorem project_bracket (P Q : MTQuotient r s) (E : Mat s) (X Y : Mat r) :
    Q.q * (Y * (Q.sectionMap * E * P.q) - (Q.sectionMap * E * P.q) * X) * P.sectionMap =
      Q.l Y * E - E * P.l X := by
  simp only [Matrix.mul_sub,Matrix.sub_mul,MTQuotient.l_apply,Matrix.mul_assoc,P.right_inv,Matrix.mul_one]
  rw [←Matrix.mul_assoc Q.q Q.sectionMap,Q.right_inv,Matrix.one_mul]

private theorem ratio_commutes [NeZero s] {X Y E F : Mat s} (he : E.det ≠ 0) (hf : F.det ≠ 0)
    {c d : ℂ} (hc : Y * E - E * X = c • E) (hd : Y * F - F * X = d • F) :
    (E⁻¹ * F) * X = X * (E⁻¹ * F) := by
  have ht {G : Mat s} (hg : G.det ≠ 0) {a : ℂ} (ha : Y * G - G * X = a • G) :
      Y.trace - X.trace = a * (s : ℂ) := by
    have hu := isUnit_iff_ne_zero.mpr hg
    have hh := congrArg (fun B : Mat s => (B * G⁻¹).trace) ha
    dsimp only at hh
    rw [smul_mul_assoc,sub_mul,mul_assoc Y,mul_nonsing_inv _ hu,mul_one,trace_smul,trace_sub,
      trace_mul_comm (G * X),←mul_assoc,nonsing_inv_mul _ hu,one_mul] at hh
    simpa using hh
  have hcd : c = d := mul_right_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne s)) ((ht he hc).symm.trans (ht hf hd))
  subst d
  let T := E⁻¹ * F
  have hu := isUnit_iff_ne_zero.mpr he
  have hT : E * T = F := by simp only [T,←mul_assoc,mul_nonsing_inv _ hu,one_mul]
  have hh := congrArg (· * T) hc
  simp only [sub_mul,smul_mul_assoc,mul_assoc,hT] at hh
  have hk : F * X = E * (X * T) := sub_right_inj.mp (hd.trans hh.symm)
  simpa only [T,←mul_assoc,nonsing_inv_mul _ hu,one_mul] using congrArg (E⁻¹ * ·) hk

private theorem map_scale (σ : ℂ ≃+* ℂ) (c : ℂ) (E : Mat s) :
    (c • E).map σ = σ c • E.map σ :=
  Matrix.ext fun _ _ => map_mul σ _ _

theorem projectively_rational_of_conjugates [NeZero s] {E : Mat s} (he : E.det ≠ 0)
    (hσ : ∀ σ : ℂ ≃+* ℂ, ∃ c : ℂ, E.map σ = c • E) :
    ∃ (R : RationalChange s) (c : ℂ), E = c • R.l := by
  obtain ⟨i,hi⟩ : ∃ i, E i 0 ≠ 0 := by
    by_contra! h
    exact he (det_eq_zero_of_column_eq_zero 0 h)
  let F := (E i 0)⁻¹ • E
  have hd : F.det ≠ 0 := by
    unfold F
    rw [det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hi)) he
  have hfixed (σ : ℂ ≃+* ℂ) : F.map σ = F := by
    obtain ⟨c,hc⟩ := hσ σ
    have hm' : σ (E i 0) = c * E i 0 := congrArg (fun X : Mat s => X i 0) hc
    have hc' : c ≠ 0 := (mul_ne_zero_iff.mp (hm' ▸ (map_ne_zero σ).mpr hi)).1
    unfold F
    rw [map_scale,map_inv₀,hm',hc,smul_smul,_root_.mul_inv_rev,mul_assoc,inv_mul_cancel₀ hc',mul_one]
  obtain ⟨R,hR⟩ := RankZeroTorus.rationalChange_of_fixed hd hfixed
  exact ⟨R,E i 0,by rw [hR,show F = (E i 0)⁻¹ • E from rfl,smul_smul,mul_inv_cancel₀ hi,one_smul]⟩

include hw in
/-- No invariance of the projections under individual loops is required.
Only the scalar commutant on the source and uniqueness of the
projected comparisons enter. -/
theorem projectively_rational_block [NeZero s] (P Q : MTQuotient r s) {E : Mat s} (he : E.det ≠ 0)
    (hc : ∀ M : Mat s, (∀ X ∈ lie (V.algebraicMonodromy z), M * P.l X = P.l X * M) →
      ∃ c : ℂ, M = c • (1 : Mat s))
    (hf : StepMatch (A := A) V W q (Q.sectionMap * E * P.q) z z)
    (hu : ∀ L : Mat r, StepMatch (A := A) V W q L z z →
      ∃ c : ℂ, Q.q * L * P.sectionMap = c • E) :
    ∃ (R : RationalChange s) (c : ℂ), E = c • R.l := by
  let D := V.directSum W hw
  have hr {X Y : Mat r} (hj : block X Y ∈ lie (D.algebraicMonodromy z)) :
      ∃ c : ℂ, Q.l Y * E - E * P.l X = c • E := by
    obtain ⟨c,h⟩ := hu _ (hf.joint_lie hj)
    exact ⟨c,(project_bracket P Q E X Y).symm.trans h⟩
  apply projectively_rational_of_conjugates he
  intro σ
  have hk (X) (hx : X ∈ lie (V.algebraicMonodromy z)) :
      (E⁻¹ * E.map σ) * P.l X = P.l X * (E⁻¹ * E.map σ) := by
    obtain ⟨Y,hY⟩ := lift_first (A := A) V W hw hx
    obtain ⟨c,hc'⟩ := hr hY
    have hh := (D.rational_algebraicMonodromy z).map_mem_lie σ.symm hY
    have hmap : (block X Y).map σ.symm = block (X.map σ.symm) (Y.map σ.symm) :=
      block_map _ _ σ.symm.toRingHom
    rw [hmap] at hh
    obtain ⟨d,hd⟩ := hr hh
    have hv := congrArg (fun B : Mat s => B.map σ) hd
    have hid (B : Mat s) : (B.map σ.symm).map σ = B := Matrix.ext fun _ _ => σ.apply_symm_apply _
    dsimp only at hv
    rw [Matrix.map_sub _ σ.map_sub,Matrix.map_mul,Matrix.map_mul,P.l_map,Q.l_map,hid,hid,map_scale] at hv
    exact ratio_commutes he (det_map_aut σ he) hc' hv
  obtain ⟨c,hc'⟩ := hc _ hk
  refine ⟨c,?_⟩
  simpa only [←mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr he),one_mul,mul_smul_comm,mul_one]
    using congrArg (E * ·) hc'

end
end ZilberPink.Coordinates.Descent

/-! A polynomially dependent pair of disk germs on punctured lines. -/

namespace ZilberPink.PlaneBranch

open Coordinates AffineLine Set Function Filter MvPolynomial
open scoped Topology
noncomputable section

variable {P Q : Finset ℂ} {H : ℂ → ℂ → Prop} {p : Poly}

private theorem model_near_graph {x : ℂ} {f : ℂ → ℂ}
    (hx : x ∉ P) (hy : f 0 ∉ Q) (hf : AnalyticAt ℂ f 0) (hp : p ≠ 0)
    (he : ∀ᶠ t in 𝓝 0, eval ![x+t, f t] p = 0) (hh : ∀ᶠ t in 𝓝 0, H (x+t) (f t)) :
    ∃ (B : ModelObj) (a : B.X → Space P) (b : B.X → Space Q) (z : B.X),
      B.M.RegularInCharts (model P) a ∧ B.M.RegularInCharts (model Q) b ∧ DenseRange a ∧
        B.M.Near z (fun u => H (coord (a u)) (coord (b u))) := by
  obtain ⟨q, B, a, b, ha, hb, hd, hs, hq, hv⟩ := exists_model hx hy hf hp he
  obtain ⟨t, ⟨z, hz, hw⟩, hft, hqt, hht⟩ :=
    (hv.and_eventually (hf.eventually_analyticAt.and (hq.eventually_nhds.and hh.eventually_nhds))).exists
  have hu : AnalyticAt ℂ (fun u : ℂ => u-x) (coord (a z)) := analyticAt_id.sub analyticAt_const
  have ht : Tendsto (fun u : ℂ => u-x) (𝓝 (coord (a z))) (𝓝 t) := by
    simpa [hz] using hu.continuousAt.tendsto
  have hF : Branch q (coord (a z)) (coord (b z)) (fun u => f (u-x)) := by
    refine ⟨hft.comp_of_eq hu (by simp [hz]), by simp [hz, hw], ?_⟩
    filter_upwards [ht.eventually hqt] with u hh'
    simpa using hh'
  have hA : Continuous (fun u : B.M.Points => coord (a (B.M.value u))) :=
    continuous_subtype_val.comp ((classicalLine P).symm.continuous.comp ha.onPoints.continuous)
  have hB : Continuous (fun u : B.M.Points => coord (b (B.M.value u))) :=
    continuous_subtype_val.comp ((classicalLine Q).symm.continuous.comp hb.onPoints.continuous)
  refine ⟨B, a, b, z, ha, hb, hd, (B.M.eventually_point_iff z
    (fun u => H (coord (a (B.M.value u))) (coord (b (B.M.value u))))).mp ?_⟩
  filter_upwards [((hA.prodMk hB).tendsto (B.M.point z)).eventually (hF.graph (hs z).2),
    (hA.tendsto (B.M.point z)).eventually (ht.eventually hht)] with u hg hu'
  have heq : f (coord (a (B.M.value u))-x) = coord (b (B.M.value u)) := hg (hs _).1
  simpa [heq] using hu'

private theorem moving_deriv {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hn : ¬ ∀ᶠ t in 𝓝 (0 : ℂ), f t = f 0) :
    ∃ᶠ t in 𝓝 (0 : ℂ), deriv f t ≠ 0 := by
  by_contra! h
  obtain ⟨s, hs, he⟩ := Metric.mem_nhds_iff.mp (hf.eventually_analyticAt.and h)
  apply hn
  filter_upwards [Metric.ball_mem_nhds _ hs] with t ht
  exact Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
    (fun _ hu => (he hu).1.differentiableAt.differentiableWithinAt)
    (fun _ hu => (he hu).2) ht (Metric.mem_ball_self hs)

/-- A relation along the pair holds in a classical neighborhood on a smooth
algebraic model dominant over the first line. Both derivatives may vanish at zero. -/
theorem model_near_arc {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hn : ¬ ∀ᶠ t in 𝓝 0, f t = f 0)
    (hx : f 0 ∉ P) (hy : g 0 ∉ Q) (hp : p ≠ 0)
    (he : ∀ᶠ t in 𝓝 0, eval ![f t, g t] p = 0) (hh : ∀ᶠ t in 𝓝 0, H (f t) (g t)) :
    ∃ (B : ModelObj) (a : B.X → Space P) (b : B.X → Space Q) (z : B.X),
      B.M.RegularInCharts (model P) a ∧ B.M.RegularInCharts (model Q) b ∧
        DenseRange a ∧ B.M.Near z (fun u => H (coord (a u)) (coord (b u))) := by
  have h₁ := hf.continuousAt.eventually (P.finite_toSet.isClosed.isOpen_compl.eventually_mem hx)
  have h₂ := hg.continuousAt.eventually (Q.finite_toSet.isClosed.isOpen_compl.eventually_mem hy)
  obtain ⟨t, hd, ⟨ha, hb⟩, ⟨hu, hv⟩, hq, ht⟩ :=
    ((moving_deriv hf hn).and_eventually ((hf.eventually_analyticAt.and hg.eventually_analyticAt).and
      ((h₁.and h₂).and (he.eventually_nhds.and hh.eventually_nhds)))).exists
  let K := ha.hasStrictDerivAt.localInverse _ _ _ hd
  let D := fun s => K (f t+s)
  have hD₀ : D 0 = t := by
    simpa only [D, add_zero] using (ha.hasStrictDerivAt.eventually_left_inverse hd).self_of_nhds
  have hplus : AnalyticAt ℂ (fun s : ℂ => f t+s) 0 := analyticAt_const.add analyticAt_id
  have hD : AnalyticAt ℂ D 0 := (ha.analyticAt_localInverse hd).comp_of_eq hplus (add_zero _)
  have hDK : ∀ᶠ s in 𝓝 (0 : ℂ), f (D s) = f t + s := by
    have hT : Tendsto (fun s : ℂ => f t+s) (𝓝 0) (𝓝 (f t)) := by simpa using hplus.continuousAt.tendsto
    exact hT.eventually (ha.hasStrictDerivAt.eventually_right_inverse hd)
  have hT : Tendsto D (𝓝 0) (𝓝 t) := hD₀ ▸ hD.continuousAt.tendsto
  refine model_near_graph (x := f t) (f := g ∘ D) hu (by rwa [comp_apply, hD₀])
    (hb.comp_of_eq hD hD₀) hp ?_ ?_
  · filter_upwards [hT.eventually hq, hDK] with s hs hk
    rwa [hk] at hs
  · filter_upwards [hT.eventually ht, hDK] with s hs hk
    rwa [hk] at hs

end
end ZilberPink.PlaneBranch

/-! A dominant map to a punctured line is open in the classical topology. -/

namespace ZilberPink.PlaneBranch

open Coordinates AffineLine Set Function Filter
open scoped Topology
noncomputable section

variable {A : ModelObj} {P : Finset ℂ} {f : A.X → Space P} {x : A.X} {H : ℂ → Prop}

theorem eventually_of_dominant (hf : A.M.RegularInCharts (model P) f) (hd : DenseRange f)
    (hh : A.M.Near x (fun y => H (coord (f y)))) : ∀ᶠ t in 𝓝 (coord (f x)), H t := by
  by_contra hn
  obtain ⟨L⟩ := A.smooth.2.exists_local_plot x
  let g := coord ∘ f ∘ L.g
  have hg : AnalyticAt ℂ g 0 := Fuchsian.RealizedFamily.analytic_coord (hf.preservesPlots L.plot)
  have h₀ : g 0 = coord (f x) := by simp only [g, comp_apply, L.center]
  have he : ∀ᶠ t in 𝓝 0, H (g t) := L.plot.eventually_of_near (L.center.symm ▸ hh)
  have hs : ComplexGerms.ZerosAt (univ : Set (Vec (Order.height (whole A.X)).toNat)) 0 :=
    ⟨∅, by simp, by simp⟩
  have ht := hs.eventually_eq_of_omitted hg (D := {t | H t}) (by rwa [h₀]) (he.mono fun _ h _ => h)
  have hnear : A.M.Near x (fun y => f y = f x) :=
    L.near_of_eventually (ht.mono fun _ h => coord_injective ((h (mem_univ _)).trans h₀))
  letI := (model P).t1
  have hall : f ⁻¹' {f x} = univ := A.smooth.eq_univ_of_near (isClosed_singleton.preimage hf.continuous) hnear
  have hr : range f ⊆ {f x} := by
    rintro _ ⟨u, rfl⟩
    exact hall.ge (mem_univ u)
  have hc : univ ⊆ {f x} := by rw [← hd.closure_range]; exact closure_minimal hr isClosed_singleton
  have hi : (P : Set ℂ)ᶜ ⊆ {coord (f x)} := fun u hu => congrArg coord (hc (mem_univ (of u hu)))
  exact P.finite_toSet.infinite_compl ((finite_singleton _).subset hi)

end
end ZilberPink.PlaneBranch
