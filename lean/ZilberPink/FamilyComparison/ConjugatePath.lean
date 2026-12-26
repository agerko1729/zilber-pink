import ZilberPink.AffineLoopConnected
import ZilberPink.ArithmeticOrbitNear
import ZilberPink.PeriodRationalImageTest
import ZilberPink.ProjectiveDensity
import ZilberPink.RiemannArithmeticPath

/-!
# A path between arithmetic conjugates

Here the automorphism is prescribed. The proof makes no assertion about the
homotopy class of the resulting path.
-/

/-!
## Paths between arithmetic conjugates

A generic point of a small tuple chart has a prescribed pattern of
zeros for any finite list of polynomials. This pattern depends only
on the arithmetic orbit. Apply this to tests for a finite cover by
path-connected constructible sets
-/

namespace ZilberPink.AffineTest
open Set Filter Coordinates Specialization MvPolynomial Metric
open scoped Topology
open private Test.finite_tests from ZilberPink.RiemannArithmeticSpecialize
noncomputable section
variable {n d : ℕ} {x : Vec n}

/-- A complex polynomial vanishing on a tuple chart vanishes at
every conjugate of its center. Approximate by algebraic tuples before
applying continuity of the polynomial with conjugated coefficients. -/
private theorem chart_zero (C : Chart x d) {r : ℝ} (hr : 0 < r) (p : Poly (Fin n))
    (h : ∀ u ∈ ball 0 r, eval (C.g u) p = 0) (τ : ArithmeticAut) :
    eval (τ ∘ x) p = 0 := by
  let q := p.map τ.symm.toRingHom
  have he (y : Vec n) : eval (τ ∘ y) p = τ (eval y q) :=
    RationalEquations.eval_comp_aut τ.toRingEquiv y p
  rw [he, map_eq_zero]
  by_contra hn
  let f := fun y : Vec n => y ∘ C.idx - x ∘ C.idx
  have hf : Continuous f := (continuous_pi fun i => continuous_apply (C.idx i)).sub continuous_const
  have hb : f x ∈ ball 0 r := by simpa only [f, sub_self] using mem_ball_self hr
  have ht := (hf.continuousAt.eventually (isOpen_ball.mem_nhds hb)).and
    (C.recover.and (q.continuous_eval.continuousAt.eventually_ne hn))
  obtain ⟨y,⟨hy, hc, hn⟩, ha, hs⟩ := mem_closure_iff_nhds.mp (algebraic_dense x) _ ht
  have hτ : τ ∘ y = y := funext fun i => τ.commutes ⟨y i, mem_algebraicClosure_iff.mpr (ha i)⟩
  have hz := h _ hy
  rw [hc hs,←hτ, he, map_eq_zero] at hz
  exact hn hz

private theorem Test.reach_pattern {S : Set (Vec n)} (h : Test S)
    (hs : ∀ τ : ArithmeticAut, ∀ x ∈ S, τ ∘ x ∈ S) (hx : x ∈ S) (F : Finset (Poly (Fin n))) :
    ∃ y, JoinedIn S x y ∧ ∀ p ∈ F, eval y p = 0 ↔ ∀ τ : ArithmeticAut, eval (τ ∘ x) p = 0 := by
  classical
  obtain ⟨d,⟨C⟩⟩ := exists_chart x
  have ht : Tendsto C.g (𝓝 0) (𝓝 x) := by simpa only [C.center] using C.analytic.continuousAt.tendsto
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (C.analytic.eventually_analyticAt.and
    (C.lands.and (ht.eventually (h.eventually_specializes hs hx))))
  let B := ball (0 : Vec d) r
  let D := F.filter fun p => ∃ t ∈ B, eval (C.g t) p ≠ 0
  let Z := fun p : Poly (Fin n) => {t ∈ B | eval (C.g t) p = 0}
  have hz : LowerDimension.Small d (⋃ p ∈ (D : Set _), Z p) := by
    refine LowerDimension.Small.biUnion D.finite_toSet.countable fun p hp => ?_
    refine LowerDimension.small_zeros isOpen_ball (convex_ball _ _).isPreconnected
      (fun t ht => ?_) (Finset.mem_filter.mp hp).2
    exact AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (hb ht).1) p
  have h₀ : (0 : Vec d) ∈ B := mem_ball_self hr
  obtain ⟨u, hu, hn⟩ := mem_closure_iff_nhds.mp (hz.dense_complement 0) _ (isOpen_ball.mem_nhds h₀)
  have hc := ((convex_ball (0 : Vec d) r).isPathConnected ⟨_, h₀⟩).joinedIn _ h₀ _ hu
  have hj : JoinedIn S (C.g 0) (C.g u) :=
    (hc.map_continuousOn (fun _ ht => (hb ht).1.continuousAt.continuousWithinAt)).mono
      (image_subset_iff.mpr fun _ ht => (hb ht).2.2 (hb ht).2.1)
  rw [C.center] at hj
  refine ⟨C.g u, hj, fun p hp => ⟨fun he => ?_, eval_zero_of_conjugates (hb hu).2.1⟩⟩
  refine chart_zero C hr p fun t ht => ?_
  by_contra hh
  have hd : p ∈ D := Finset.mem_filter.mpr ⟨hp, t, ht, hh⟩
  exact hn (mem_iUnion₂.mpr ⟨p, hd, hu, he⟩)

private theorem Test.joined_conjugate_fin {S : Set (Vec n)} (h : Test S)
    (hs : ∀ τ : ArithmeticAut, ∀ x ∈ S, τ ∘ x ∈ S) (hx : x ∈ S) (τ : ArithmeticAut) :
    JoinedIn S x (τ ∘ x) := by
  classical
  obtain ⟨J, hJ, A, hA, he⟩ := h.connected_pieces
  letI := hJ
  letI := Fintype.ofFinite J
  choose T hT using fun j => Test.finite_tests (hA j).1
  let F := Finset.univ.biUnion T
  obtain ⟨u, hu, hu'⟩ := h.reach_pattern hs hx F
  obtain ⟨v, hv, hv'⟩ := h.reach_pattern hs (hs τ x hx) F
  obtain ⟨j, hj⟩ := mem_iUnion.mp (he ▸ hu.target_mem)
  have hk : v ∈ A j := by
    refine hT j _ hj v fun p hp => ?_
    have hp' : p ∈ F := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hp⟩
    rw [hu' p hp', hv' p hp']
    refine ⟨fun h σ => h (τ.trans σ), fun h σ => ?_⟩
    have h' : (τ.symm.trans σ) ∘ (τ ∘ x) = σ ∘ x := funext fun i =>
      congrArg σ (τ.symm_apply_apply (x i))
    rw [←h']
    exact h _
  exact (hu.trans (((hA j).2.joinedIn _ hj _ hk).mono (he.symm ▸ subset_iUnion A j))).trans hv.symm

theorem Test.joined_conjugate {J : Type} [Finite J] {S : Set (J → ℂ)} (h : Test S)
    (hs : ∀ τ : ArithmeticAut, ∀ y ∈ S, τ ∘ y ∈ S) {y : J → ℂ} (hy : y ∈ S) (τ : ArithmeticAut) :
    JoinedIn S y (τ ∘ y) := by
  letI := Fintype.ofFinite J
  let e := Fintype.equivFin J
  let f : Vec (Fintype.card J) → J → ℂ := fun x => x ∘ e
  have he : f (y ∘ e.symm) = y := funext fun j => congrArg y (e.symm_apply_apply j)
  have ht : Test (f ⁻¹' S) := h.preimage fun j => Expression.proj (e j)
  have hx : y ∘ e.symm ∈ f ⁻¹' S := show f _ ∈ S by rwa [he]
  have hp := ht.joined_conjugate_fin (fun σ x hx => hs σ (f x) hx) hx τ
  have hf : Continuous f := continuous_pi fun i => continuous_apply (e i)
  have hj := (hp.map_continuousOn hf.continuousOn).mono (image_preimage_subset f S)
  change JoinedIn S (f (y ∘ e.symm)) (τ ∘ f (y ∘ e.symm)) at hj
  rwa [he] at hj

end
end ZilberPink.AffineTest

/-!
## Paths of auxiliary data above a loop in a marked affine chart
-/

namespace ZilberPink.Coordinates.ProjectiveModel
open Function Set Filter AffineTest
open scoped unitInterval Topology
noncomputable section
variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n) {b : M.Points} {j : Fin n}

private theorem test_chart_range (j : Fin n) :
    Test {w : Vec n | ∃ x : X, M.rep x j ≠ 0 ∧ M.chart j x = w} := by
  obtain ⟨C, D, hC, hD, hM⟩ := M.locallyClosed
  have he : {w : Vec n | ∃ x : X, M.rep x j ≠ 0 ∧ M.chart j x = w} =
      {w | w j = 1} ∩ (C ∩ Dᶜ) := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      have hh := (hM _ (M.nonzero x)).mpr ⟨x, 1, one_ne_zero,(one_smul _ _).symm⟩
      exact ⟨div_self hx,(M.cone_chart hx hC).mp hh.1,(M.cone_chart hx hD).not.mp hh.2⟩
    rintro ⟨hj, hw⟩
    change w j = 1 at hj
    have hn : w ≠ 0 := fun h => one_ne_zero (hj.symm.trans (congrFun h j))
    obtain ⟨x, c, hc, he⟩ := (hM _ hn).mp hw
    have h : c * M.rep x j = 1 := (congrFun he j).symm.trans hj
    refine ⟨x, right_ne_zero_of_mul (h.trans_ne one_ne_zero), funext fun i => ?_⟩
    calc
      M.chart j x i = w i / w j := by rw [he];exact (mul_div_mul_left _ _ hc).symm
      _ = w i := by rw [hj, div_one]
  rw [he]
  exact (Test.eq (Expression.proj j) (Expression.const _)).inter (hC.test.inter hD.test.compl)

/-- A prescribed arithmetic conjugation fixing the base coordinates is
realized along some based loop, without any genericity assumption. -/
theorem conjugate_loop_data (hM : M.StableOverAlgebraics) (hj : M.rep (M.value b) j ≠ 0)
    {J : Type} [Finite J] {S : Set (Fin n ⊕ J → ℂ)} (h : Test S)
    (hs : ∀ τ : ArithmeticAut, ∀ u ∈ S, τ ∘ u ∈ S)
    (y : J → ℂ) (hy : Sum.elim (M.chart j (M.value b)) y ∈ S)
    (τ : ArithmeticAut) (he : τ ∘ M.chart j (M.value b) = M.chart j (M.value b)) :
    ∃ (γ : Path b b) (r : I → J → ℂ), Continuous r ∧ r 0 = y ∧ r 1 = τ ∘ y ∧
      ∀ a, Sum.elim (M.chart j (M.value (γ a))) (r a) ∈ S := by
  let T := S ∩ {u | ∃ x : X, M.rep x j ≠ 0 ∧ M.chart j x = u ∘ Sum.inl}
  have ht : Test T := h.inter ((M.test_chart_range j).preimage fun k => Expression.proj (Sum.inl k))
  have ht' : ∀ φ : ArithmeticAut, ∀ u ∈ T, φ ∘ u ∈ T := by
    rintro φ u ⟨hu, x, hx, hv⟩
    obtain ⟨hk, hh⟩ := hM.chart_act φ hx
    exact ⟨hs φ u hu, hM.act φ x, hk, hh.trans (congrArg (φ ∘ ·) hv)⟩
  let z := Sum.elim (M.chart j (M.value b)) y
  have hz : z ∈ T := ⟨hy, M.value b, hj, rfl⟩
  obtain ⟨p, hp⟩ := ht.joined_conjugate ht' hz τ
  choose u hu hv using fun t => (hp t).2
  have ht : Continuous (M.chart j ∘ u) := by
    rw [show M.chart j ∘ u = fun t => p t ∘ Sum.inl from funext hv]
    exact continuous_pi fun i => (continuous_apply _).comp p.continuous
  have hc : Continuous (M.point ∘ u) := by
    refine continuous_iff_continuousAt.mpr fun t U hU => ?_
    obtain ⟨W, hW, hh⟩ := ((M.eventually_point_iff (u t) (· ∈ U)).mp hU).in_chart (hu t)
    exact (ht.continuousAt.eventually hW).mono fun a ha => hh _ (hu a) ha
  have h₀ : M.chart j (u 0) = M.chart j (M.value b) := by rw [hv, p.source];rfl
  have h₁ : M.chart j (u 1) = M.chart j (M.value b) := by rw [hv, p.target];exact he
  let γ : Path b b :=
    { toFun := M.point ∘ u
      continuous_toFun := hc
      source' := congrArg M.point (eq_of_chart_eq (hu 0) hj h₀)
      target' := congrArg M.point (eq_of_chart_eq (hu 1) hj h₁) }
  refine ⟨γ, fun t => p t ∘ Sum.inr, continuous_pi fun i => (continuous_apply _).comp p.continuous,
    congrArg (· ∘ Sum.inr) p.source, congrArg (· ∘ Sum.inr) p.target, fun a => ?_⟩
  have he : Sum.elim (M.chart j (u a)) (p a ∘ Sum.inr) = p a := by
    rw [hv]
    ext i
    cases i <;> rfl
  exact he.symm ▸ (hp a).1

end
end ZilberPink.Coordinates.ProjectiveModel
