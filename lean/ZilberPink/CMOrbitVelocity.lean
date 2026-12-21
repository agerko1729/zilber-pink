import ZilberPink.BKUTorusDensity
import ZilberPink.CMGenericFlags
import ZilberPink.RealGroupOrbit
import ZilberPink.LocalRealExp
import ZilberPink.BoundaryPositivitySplit

/-!
# Velocities of real curves approximable by rational matrices

At an orbit of rank zero, products over the finite set of conjugate
gradings give such curves. Polynomial interpolation separates the
contribution of the original grading to their derivatives. Density of
rank-zero flags and continuity of the splitting give a velocity at
every polarized flag. Varying the flag gives all directions transverse
to the centralizer of its grading.
-/

namespace ZilberPink.Coordinates.RationalOrbit

open Filter Set RankZeroTorus
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {G : Set (Mat r)} {A B : Mat r}

/-- Matrices on the real identity component admitting a rational change of basis. -/
def points (G : Set (Mat r)) : Set (Mat r) :=
  {T ∈ realIdentityGroup G | ∃ e : RationalChange r, e.l = T}

/-- Closure of the rational matrices, restricted to the real identity component. -/
def limits (G : Set (Mat r)) : Set (Mat r) := realIdentityGroup G ∩ closure (points G)

theorem one_mem (hG : RationalGroup G) : (1 : Mat r) ∈ limits G :=
  ⟨hG.one_mem_realIdentityGroup, subset_closure ⟨hG.one_mem_realIdentityGroup, 1, rfl⟩⟩

theorem mul_mem (hG : RationalGroup G) (ha : A ∈ limits G) (hb : B ∈ limits G) :
    A * B ∈ limits G := by
  refine ⟨hG.mul_mem_realIdentityGroup ha.1 hb.1,
    map_mem_closure₂ continuous_mul ha.2 hb.2 ?_⟩
  rintro _ ⟨hx, e, rfl⟩ _ ⟨hy, f, rfl⟩
  exact ⟨hG.mul_mem_realIdentityGroup hx hy, e * f, rfl⟩

private theorem mul_deriv {f g : ℝ → Mat r} (hf : HasDerivAt f A 0) (hg : HasDerivAt g B 0) :
    HasDerivAt (fun t => f t * g t) (A * g 0 + f 0 * B) 0 := by
  refine (hf.hasFDerivAt.fun_mul' hg.hasFDerivAt).hasDerivAt.congr_deriv ?_
  change f 0 * ((1 : ℝ) • B) + ((1 : ℝ) • A) * g 0 = _
  simp only [one_smul, add_comm]

/-- Velocities at the identity of real analytic curves in the closure. -/
def velocities (hG : RationalGroup G) : Submodule ℝ (Mat r) where
  carrier := {X | ∃ f : ℝ → Mat r, f 0 = 1 ∧ AnalyticAt ℝ f 0 ∧
    HasDerivAt f X 0 ∧ ∀ᶠ t in 𝓝 0, f t ∈ limits G}
  zero_mem' := ⟨fun _ => 1, rfl, analyticAt_const, hasDerivAt_const _ _, Eventually.of_forall fun _ => one_mem hG⟩
  add_mem' := by
    rintro X Y ⟨f, hf, af, df, ef⟩ ⟨g, hg, ag, dg, eg⟩
    refine ⟨fun t => f t * g t, by simp [hf, hg], af.fun_mul ag, ?_, ?_⟩
    · simpa only [hf, hg, one_mul, mul_one] using mul_deriv df dg
    exact (ef.and eg).mono fun _ h => mul_mem hG h.1 h.2
  smul_mem' := by
    rintro c X ⟨f, hf, af, df, ef⟩
    let j := fun t : ℝ => t * c
    have h : j 0 = 0 := zero_mul _
    have a : AnalyticAt ℝ j 0 := analyticAt_id.fun_mul analyticAt_const
    have d : HasDerivAt j c 0 := by simpa using (hasDerivAt_id (0 : ℝ)).mul_const c
    exact ⟨f ∘ j, by simp [h, hf], (h.symm ▸ af).comp a, df.scomp_of_eq 0 d h.symm,
      a.continuousAt.tendsto.eventually (h.symm ▸ ef)⟩

private theorem at_rationals (hG : RationalGroup G) {f : ℝ → Mat r} (hf : f 0 = 1)
    (ha : AnalyticAt ℝ f 0) (hd : HasDerivAt f A 0)
    (hm : ∀ᶠ t in 𝓝 0, f t ∈ G ∧ ((∃ q : ℚ, (q : ℝ) = t) → ∃ e : RationalChange r, e.l = f t)) :
    A ∈ velocities hG := by
  let R := {T : Mat r | T.map (starRingEnd ℂ) = T}
  have hr : IsClosed R := isClosed_eq
    (continuous_pi fun i => continuous_pi fun j =>
      Complex.continuous_conj.comp ((continuous_apply j).comp (continuous_apply i))) continuous_id
  have hp : points G ⊆ R := fun _ h => (JoinedIn.target_mem h.1).2
  have hnear := (hf ▸ ha.continuousAt.tendsto).eventually hG.eventually_mem_realIdentityGroup
  refine ⟨f, hf, ha, hd, ?_⟩
  filter_upwards [hm, hnear, ha.eventually_analyticAt, (hm.and hnear).eventually_nhds] with t ht he hat hh
  have hx : f t ∈ closure (points G) := by
    apply mem_closure_iff_nhds.mpr
    intro U hu
    obtain ⟨y, hy, hrat⟩ := mem_closure_iff_nhds.mp (Rat.denseRange_cast t) _
      (hh.and (hat.continuousAt hu))
    obtain ⟨e, he'⟩ := hy.1.1.2 hrat
    refine ⟨f y, hy.2, hy.1.2 hy.1.1.1 ?_, e, he'⟩
    rw [←he']
    exact e.map_l_aut (starRingAut (R := ℂ))
  exact ⟨he ht.1 (closure_minimal hp hr hx), hx⟩

variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

private theorem factor_deriv (i : Index w a B) (hb : B.det ≠ 0) (c : ℂ) :
    let u := fun t : ℝ => 1 + (t : ℂ) * c
    let f := fun t => i.factor (u t) (u t)⁻¹
    AnalyticAt ℝ f 0 ∧ HasDerivAt f (c • i.val) 0 := by
  let u := fun t : ℝ => 1 + (t : ℂ) * c
  have hz : u 0 = 1 := by simp [u]
  have hu : AnalyticAt ℝ u 0 :=
    analyticAt_const.fun_add ((Complex.ofRealCLM.analyticAt _).fun_mul analyticAt_const)
  have hd : HasDerivAt u c 0 := by
    simpa only [id_eq, one_mul] using (((hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const c).const_add 1).comp_ofReal
  let d := fun (t : ℝ) (j : Fin r) => u t ^ (2 * a j - w)
  let L := LinearMap.toContinuousLinearMap (Matrix.diagonalLinearMap (Fin r) ℂ ℂ)
  let g := fun t => i.frame * L (d t) * i.frame⁻¹
  have he : (fun t => i.factor (u t) (u t)⁻¹) =ᶠ[𝓝 0] g := by
    filter_upwards [hu.continuousAt.eventually_ne (by rw [hz]; exact one_ne_zero)] with t ht
    have hh (j) : u t ^ a j * (u t)⁻¹ ^ (w - a j) = d t j := by
      rw [inv_zpow, ←zpow_neg, ←zpow_add₀ ht, show a j + -(w - a j) = 2 * a j - w by omega]
    exact congrArg (fun v : Vec r => i.frame * L v * i.frame⁻¹) (funext hh)
  have ha : AnalyticAt ℝ d 0 := AnalyticAt.pi fun j => hu.zpow (by rw [hz]; exact one_ne_zero)
  have ag : AnalyticAt ℝ g 0 :=
    (analyticAt_const.fun_mul (((L.restrictScalars ℝ).analyticAt _).comp ha)).fun_mul analyticAt_const
  let b := fun j => ((2 * a j - w : ℤ) : ℂ)
  have dd : HasDerivAt d (c • b) 0 := by
    apply hasDerivAt_pi.mpr
    intro j
    have h := (hasDerivAt_zpow (2 * a j - w) (1 : ℂ) (.inl one_ne_zero)).scomp_of_eq 0 hd hz.symm
    simpa only [Function.comp_def, one_zpow, mul_one, Pi.smul_apply] using h
  have dg : HasDerivAt g (c • i.val) 0 := by
    have h := (L.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 dd
    refine (mul_deriv (mul_deriv (hasDerivAt_const 0 i.frame) h)
      (hasDerivAt_const 0 i.frame⁻¹)).congr_deriv ?_
    simp only [zero_mul, mul_zero, zero_add, add_zero]
    change i.frame * L (c • b) * i.frame⁻¹ = _
    rw [map_smul, mul_smul_comm, smul_mul_assoc, ←i.grading hb]
    rfl
  exact ⟨ag.congr he.symm, dg.congr_of_eventuallyEq he⟩

private theorem sum_mem (hG : RationalGroup G) (hB : Polarized w a Q B)
    (hT : hodgeTorus w a B ⊆ G)
    (h₀ : Filtered.rank (parabolicSpace a B) (lieSpace (rational_pointGroup w a B hB.basis)) = 0)
    [Fintype (Index w a B)] (b : Index w a B → ℂ)
    (hb : ∀ σ : ℂ ≃+* ℂ, ∀ i, b (Index.move σ i) = σ (b i)) :
    (∑ i, b i • i.val) ∈ velocities hG := by
  classical
  let u := fun (t : ℝ) i => 1 + (t : ℂ) * b i
  let f := fun (i : Index w a B) t => i.factor (u t i) (u t i)⁻¹
  let F := fun (l : List (Index w a B)) t => (l.map (fun i => f i t)).prod
  have hf (i) : f i 0 = 1 := by simp [f, u, i.factor_one hB.basis]
  have hn : ∀ᶠ t in 𝓝 0, ∀ i, u t i ≠ 0 :=
    eventually_all.mpr fun i => (show Continuous (fun t => u t i) by fun_prop).continuousAt.eventually_ne
      (by simp [u])
  have he (l : List (Index w a B)) :
      F l 0 = 1 ∧ AnalyticAt ℝ (F l) 0 ∧ HasDerivAt (F l) ((l.map (fun i => b i • i.val)).sum) 0 ∧
      ∀ t, (∀ i, u t i ≠ 0) → F l t ∈ G := by
    induction l with
    | nil => exact ⟨rfl, analyticAt_const, hasDerivAt_const _ _, fun _ _ => hG.one_mem⟩
    | cons i l ih =>
      obtain ⟨ha, hd⟩ := factor_deriv i hB.basis (b i)
      change AnalyticAt ℝ (f i) 0 at ha
      change HasDerivAt (f i) _ 0 at hd
      have hh : F (i::l) = fun t => f i t * F l t := rfl
      rw [hh, List.map_cons, List.sum_cons]
      refine ⟨by simp [hf, ih.1], ha.fun_mul ih.2.1, ?_, fun t ht => hG.mul_mem _ ?_ _ (ih.2.2.2 t ht)⟩
      · simpa only [hf, ih.1, mul_one, one_mul] using mul_deriv hd ih.2.2.1
      exact pointGroup_le _ _ _ hG hT (i.factor_mem hB.basis (ht i) (inv_ne_zero (ht i)))
  obtain ⟨h₁, ha, hd, hm⟩ := he Finset.univ.toList
  rw [Finset.sum_map_toList] at hd
  apply at_rationals hG h₁ ha hd
  filter_upwards [hn] with t ht
  refine ⟨hm t ht, ?_⟩
  rintro ⟨q, rfl⟩
  have hu (σ : ℂ ≃+* ℂ) (i) : u q (Index.move σ i) = σ (u q i) := by simp [u, hb]
  exact (norm_rational hB h₀ (u q) (fun i => (u q i)⁻¹)
    (fun i => ⟨ht i, inv_ne_zero (ht i)⟩) hu (fun σ i => by simp only [hu, map_inv₀])).2.2

theorem deriv_mem (R : Submodule ℝ (Mat r)) {f : ℝ → Mat r} {T : Mat r}
    (hd : HasDerivAt f T 0) (hm : ∀ᶠ t in 𝓝 0, f t ∈ R) : T ∈ R := by
  apply R.closed_of_finiteDimensional.mem_of_tendsto hd.tendsto_slope
  filter_upwards [hm.filter_mono nhdsWithin_le_nhds] with t ht
  rw [slope_def_module]
  exact R.smul_mem _ (R.sub_mem ht hm.self_of_nhds)

private def re (X : Mat r) : Mat r := fun i j => (X i j).re

theorem real_grade (hB : Polarized w a Q B) :
    (Complex.I • grade w a B).map (starRingEnd ℂ) = Complex.I • grade w a B := by
  change WeilHarmonic.conjugateMatrix r (Complex.I • grade w a B) = _
  rw [WeilHarmonic.conjugateMatrix_I, WeilHarmonic.grade_conj hB, smul_neg, neg_neg]

private theorem re_span (hG : RationalGroup G) {X : Mat r}
    (hX : X ∈ Submodule.span ℂ (velocities hG : Set (Mat r))) (c : ℂ) :
    re (c • X) ∈ velocities hG := by
  let R := velocities hG
  induction hX using Submodule.span_induction generalizing c with
  | mem X hx =>
    obtain ⟨f, _, _, hd, hm⟩ := show X ∈ R from hx
    have hr := deriv_mem ((WeilHarmonic.conjugateMatrix r).toLinearMap - LinearMap.id).ker hd
      (hm.mono (fun t ht => sub_eq_zero.mpr (JoinedIn.target_mem ht.1).2))
    have h : X.map (starRingEnd ℂ) = X := sub_eq_zero.mp hr
    have he : re (c • X) = c.re • X := by
      ext i j
      have hh := Complex.conj_eq_iff_re.mp (congrFun (congrFun h i) j)
      change ((c * X i j).re : ℂ) = (c.re : ℂ) * X i j
      rw [←hh]
      simp
    rw [he]
    exact R.smul_mem _ hx
  | zero =>
    have h : re (c • (0 : Mat r)) = 0 := by ext; simp [re]
    rw [h]; exact R.zero_mem
  | add X Y _ _ hx hy =>
    have h : re (c • (X + Y)) = re (c • X) + re (c • Y) := by rw [smul_add]; ext; simp [re]
    rw [h]; exact R.add_mem (hx c) (hy c)
  | smul t X _ hx => rw [smul_smul]; exact hx _

/-- At rank zero the imaginary grading is a velocity of approximable curves. -/
theorem velocity_of_rank_zero (hG : RationalGroup G) (hB : Polarized w a Q B)
    (hT : hodgeTorus w a B ⊆ G)
    (h₀ : Filtered.rank (parabolicSpace a B) (lieSpace (rational_pointGroup w a B hB.basis)) = 0) :
    Complex.I • grade w a B ∈ velocities hG := by
  classical
  let I := Index w a B
  letI : Fintype I := (finite_orbit (hB.algebraic_grade_of_rank_zero h₀)).fintype
  let k : I := origin w a B
  let R := Submodule.span ℂ (velocities hG : Set (Mat r))
  have hg : grade w a B ∈ R := by
    by_contra hn
    obtain ⟨L, hL, hl⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
    obtain ⟨ι, p, x, hk, ho, hf⟩ := interpolate (fun i : I => i.val) Subtype.val_injective k (fun _ => 0)
    let b := fun y i => 1 - MvPolynomial.eval y (p true i)
    let q := ∑ i : I, (1 - p true i) * MvPolynomial.C (L i.val)
    have he (y : ι → ℂ) : MvPolynomial.eval y q = L (∑ i : I, b y i • i.val) := by
      simp only [q, map_sum, map_mul, map_sub, map_one, MvPolynomial.eval_C, map_smul, smul_eq_mul, b]
    have hq : q = 0 := by
      let S := range (fun n : ℤ => (n : ℂ))
      apply MvPolynomial.funext_set (fun _ => S) (fun _ => infinite_range_of_injective Int.cast_injective)
      intro y hy
      have h : (∑ i : I, b y i • i.val) ∈ R := Submodule.subset_span
        (sum_mem hG hB hT h₀ (b y) (by
          intro σ i
          simp only [b, map_sub, map_one, hf y (fun j => hy j (mem_univ j)) σ true i (Index.move σ i) rfl]))
      rw [he, map_zero]
      exact (show L _ ∈ (⊥ : Submodule ℂ ℂ) from hl ▸ Submodule.mem_map_of_mem h)
    have hh := he x
    rw [hq, map_zero, Finset.sum_eq_single k] at hh
    · simp only [b, hk, sub_zero, one_smul] at hh
      exact hL hh.symm
    · intro i _ hi; simp [b, ho _ _ hi]
    · simp
  have h := re_span hG hg Complex.I
  have he : re (Complex.I • grade w a B) = Complex.I • grade w a B := by
    ext i j
    exact Complex.conj_eq_iff_re.mp (congrFun (congrFun (real_grade hB) i) j)
  rwa [he] at h

/-! ## Extending the velocity calculation to the whole orbit -/

open Module GradeProjection NormedSpace BoundaryPositivity

variable {E : Mat r}

theorem torus_translate (hG : RationalGroup G) (hb : B.det ≠ 0)
    (hT : hodgeTorus w a B ⊆ G) (he : E ∈ G) : hodgeTorus w a (E * B) ⊆ G := by
  have hd : (E * B).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero (hG.det_ne he) hb
  rw [hodgeTorus_eq_range _ _ _ hd]
  rintro _ ⟨⟨z, hz⟩, rfl⟩
  have h := hG.mul_mem _ (hG.mul_mem _ he _ (hT (torusOperator_mem w a B hb hz))) _ (hG.inv_mem he)
  simpa only [torusOperator, Matrix.mul_inv_rev, mul_assoc] using h

theorem grade_translate (w : ℤ) (a : Fin r → ℤ) (E B : Mat r) :
    grade w a (E * B) = E * grade w a B * E⁻¹ := by
  simp only [grade, Matrix.mul_inv_rev, mul_assoc]

/-- The imaginary grading at any point of the domain is an approximable velocity. -/
theorem velocity_grade (hG : RationalGroup G) (hB : Polarized w a Q B)
    (hT : hodgeTorus w a B ⊆ G) (hQ : G ⊆ similitudeGroup Q) :
    Complex.I • grade w a B ∈ velocities hG := by
  let A := fun F : Mat r => F * B⁻¹
  let S := fun F => splitting w a B (A F)
  have hu := isUnit_iff_ne_zero.mpr hB.basis
  have ha : Tendsto A (𝓝 B) (𝓝 1) := by
    rw [←B.mul_nonsing_inv hu]
    exact (continuous_id.mul continuous_const).tendsto B
  have hs : Tendsto S (𝓝 B) (𝓝 B) := by
    have h := (splitting_continuous hB).tendsto.comp ha
    rwa [splitting_one hB] at h
  have hi : ContinuousAt Inv.inv B := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hB.basis
  have hg : ContinuousAt (fun T : Mat r => Complex.I • grade w a T) B :=
    continuousAt_const.smul ((continuousAt_id.mul continuousAt_const).mul hi)
  by_contra hn
  have hh := (hg.tendsto.comp hs) ((velocities hG).closed_of_finiteDimensional.isOpen_compl.mem_nhds hn)
  obtain ⟨F, ⟨⟨_, E, he, hf⟩, h₀⟩, ⟨hd, hp⟩, hne⟩ :=
    ((CMGeneric.frequently_rank_zero hG hB hT).and_eventually ((ha.eventually (splitting_steps hB)).and hh)).exists
  have hc := hB.of_real_similitude_group hQ he
  have hk (p) : step a (S F) p = step a (E * B) p := by
    rw [←hp p, show A F * B = F by simp [A, mul_assoc, B.nonsing_inv_mul hu], hf]
  have hgrade : grade w a (S F) = grade w a (E * B) := by
    apply WeilHarmonic.matrix_eq_of_piece (a := a) hd
    intro p v hv
    have ht : v ∈ piece a (E * B) p := by
      rw [hc.piece_iff_steps, ←hk, ←hk]
      exact ⟨piece_le_step le_rfl hv, piece_le_step le_rfl (splitting_real hB (A F) p v hv)⟩
    rw [grade_piece w hd hv, grade_piece w hc.basis ht]
  change Complex.I • grade w a (S F) ∉ velocities hG at hne
  rw [hgrade] at hne
  exact hne (velocity_of_rank_zero hG hc (torus_translate hG hB.basis hT (realIdentityGroup_subset he))
    (h₀ _ hc hf))

theorem velocity_bracket (hG : RationalGroup G) (hB : Polarized w a Q B)
    (hT : hodgeTorus w a B ⊆ G) (hQ : G ⊆ similitudeGroup Q) {X : Mat r} (hX : X ∈ realLieSpace hG) :
    bracket (Complex.I • grade w a B) X ∈ velocities hG := by
  let H := Complex.I • grade w a B
  let f := fun t : ℝ => exp (t • (-X)) * H * exp (t • X)
  have hm (t : ℝ) : f t ∈ velocities hG := by
    let E := exp (t • (-X))
    have he := hG.exp_mem_realIdentityGroup ((realLieSpace hG).smul_mem t ((realLieSpace hG).neg_mem hX))
    have h := velocity_grade hG (hB.of_real_similitude_group hQ he)
      (torus_translate hG hB.basis hT (realIdentityGroup_subset he)) hQ
    have hi : E⁻¹ = exp (t • X) := by rw [←Matrix.exp_neg, smul_neg, neg_neg]
    rw [grade_translate, ←smul_mul_assoc, ←mul_smul_comm, hi] at h
    exact h
  have hd (Y : Mat r) : HasDerivAt (fun t : ℝ => exp (t • Y)) Y 0 := by
    simpa using hasDerivAt_exp_smul_const Y (0 : ℝ)
  have hf : HasDerivAt f (bracket H X) 0 := by
    refine (mul_deriv (mul_deriv (hd (-X)) (hasDerivAt_const 0 H)) (hd X)).congr_deriv ?_
    change _ = H * X - X * H
    simp only [zero_smul, exp_zero, one_mul, mul_zero, add_zero, mul_one, neg_mul]
    abel
  exact deriv_mem _ hf (.of_forall hm)

/-- Modulo the stabilizer, velocities span the entire real Lie algebra. -/
theorem decompose (hG : RationalGroup G) (hB : Polarized w a Q B)
    (hT : hodgeTorus w a B ⊆ G) (hQ : G ⊆ similitudeGroup Q) (V : realLieSpace hG) :
    ∃ X ∈ velocities hG, ∃ Y ∈ realLieSpace hG, Commute (grade w a B) Y ∧ X + Y = V.val := by
  let L := realLieSpace hG
  let A := Complex.I • grade w a B
  have ha : A ∈ L := ⟨(lieSpace hG).smul_mem _
    ((hG.grade_mem_iff hB.basis hB.basis hT).mpr (pointGroup_le _ _ _ hG hT)), real_grade hB⟩
  have hc (X : L) : bracket A X ∈ L := by
    refine ⟨GradingLie.closed_lie hG _ ha.1 _ X.property.1, ?_⟩
    change (A * X.val - X.val * A).map (starRingEnd ℂ) = A * X.val - X.val * A
    rw [Matrix.map_sub _ (map_sub _), Matrix.map_mul, Matrix.map_mul, ha.2, X.property.2]
  let D : L →ₗ[ℝ] L := (((bracket A).restrictScalars ℝ).comp L.subtype).codRestrict L hc
  have hi : Disjoint D.range D.ker := by
    apply Submodule.disjoint_def.mpr
    rintro Z ⟨X, rfl⟩ hZ
    apply Subtype.ext
    exact Submodule.disjoint_def.mp (CMGeneric.grade_disjoint w a hB.basis) _
      ⟨X.val, rfl⟩ (congrArg Subtype.val hZ)
  have he : D.range ⊔ D.ker = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h := Submodule.finrank_sup_add_finrank_inf_eq D.range D.ker
    rwa [hi.eq_bot, finrank_bot, add_zero, D.finrank_range_add_finrank_ker] at h
  obtain ⟨_, ⟨X, rfl⟩, Y, hY, h⟩ := Submodule.mem_sup.mp (show V ∈ D.range ⊔ D.ker by rw [he]; trivial)
  refine ⟨_, velocity_bracket hG hB hT hQ X.property, Y, Y.property, ?_, congrArg Subtype.val h⟩
  have hh : Commute A Y.val := sub_eq_zero.mp (congrArg Subtype.val hY)
  apply smul_right_injective (Mat r) Complex.I_ne_zero
  simpa only [A, smul_mul_assoc, mul_smul_comm] using hh.eq

end
end ZilberPink.Coordinates.RationalOrbit
