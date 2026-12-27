import ZilberPink.ArithmeticTransport.Continuity
import ZilberPink.DyadicPullLoop
import ZilberPink.GaloisFunctionAction
import ZilberPink.TernaryRigidity.Branches

/-!
# Algebraic branches and paired loops

An analytic graph may meet other branches of its defining equation at
the marked point. Successive changes of coordinates give a simple root
and a polynomial expression for the second coordinate. The last theorem,
`power_transport`, allows the first projection to ramify as well.
-/

/-!
## Resolving a marked analytic branch

A substitution Y = a + (X-b)Z separates branches through (b, a).
If the vertical derivative vanishes there, both partials vanish and
one can divide the substituted equation by (X-b)^2.
-/

namespace ZilberPink.PlaneBranch
open Filter MvPolynomial Legendre.PlaneGraph
open private analytic_eval_pair from ZilberPink.TernaryRigidity.Branches
open scoped Topology
noncomputable section

private theorem expansion (b a : ℂ) (q : Poly) :
    ∃ s : Poly, ∀ t v, eval ![t, a+(t-b)*v] q = eval ![b, a] q +
      (t-b)*(eval ![b, a] (pderiv 0 q) + eval ![b, a] (pderiv 1 q)*v) + (t-b)^2 * eval ![t, v] s := by
  induction q using MvPolynomial.induction_on with
  | C c => exact ⟨0, by simp⟩
  | add p q hp hq =>
    obtain ⟨s, hs⟩ := hp
    obtain ⟨u, hu⟩ := hq
    refine ⟨s+u, fun t v => ?_⟩
    simp only [map_add, hs, hu]
    ring
  | mul_X p j hp =>
    obtain ⟨s, hs⟩ := hp
    let l : Poly := C (eval ![b, a] (pderiv 0 p)) + C (eval ![b, a] (pderiv 1 p)) * X 1
    fin_cases j
    · refine ⟨s * X 0 + l, fun t v => ?_⟩
      simp [hs, l]
      ring
    · refine ⟨s * (C a + (X 0 - C b)*X 1) + l * X 1, fun t v => ?_⟩
      simp [hs, l]
      ring

variable {f g : ℂ → ℂ} {b : ℂ} {q : Poly}

private theorem factor_linear (hf : AnalyticAt ℂ f b) :
    ∃ u, AnalyticAt ℂ u b ∧ ∀ᶠ t in 𝓝 b, f t = f b + (t-b) * u t := by
  have ha : AnalyticAt ℂ (fun t => f t - f b) b := hf.sub analyticAt_const
  obtain ⟨u, hu, he⟩ := (natCast_le_analyticOrderAt ha (n:=1)).mp
    ((natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mpr (by simp))
  refine ⟨u, hu, he.mono fun t ht => ?_⟩
  simpa [add_comm] using (sub_eq_iff_eq_add.mp ht)

private theorem blowup (hf : AnalyticAt ℂ f b) (hq : ∀ᶠ t in 𝓝 b, eval ![t, f t] q = 0)
    (hd : eval ![b, f b] (pderiv 1 q) = 0) :
    ∃ s : Poly, ∀ t v, eval ![t, f b+(t-b)*v] q = (t-b)^2 * eval ![t, v] s ∧
      eval ![t, f b+(t-b)*v] (pderiv 1 q) = (t-b)*eval ![t, v] (pderiv 1 s) := by
  have h₀ := (hasDerivAt_value q (hasDerivAt_id b) hf.differentiableAt.hasDerivAt).unique
    ((hasDerivAt_const b (0:ℂ)).congr_of_eventuallyEq hq)
  simp only [id_eq, mul_one, hd, zero_mul, add_zero] at h₀
  obtain ⟨s, hs⟩ := expansion b (f b) q
  simp only [hq.self_of_nhds, h₀, hd, zero_mul, add_zero, mul_zero, zero_add] at hs
  refine ⟨s, fun t v => ⟨hs t v, ?_⟩⟩
  by_cases ht : t = b
  · simp [ht, hd]
  have h₁ := hasDerivAt_value q (hasDerivAt_const v t)
    (((hasDerivAt_id v).const_mul (t-b)).const_add (f b))
  have h₂ := (hasDerivAt_value s (hasDerivAt_const v t) (hasDerivAt_id v)).const_mul ((t-b)^2)
  have he := h₁.unique (h₂.congr_of_eventuallyEq (Eventually.of_forall (hs t)))
  simp only [id_eq, mul_zero, zero_add, mul_one] at he
  apply mul_left_cancel₀ (sub_ne_zero.mpr ht)
  linear_combination he

private theorem resolve_of_order (n : ℕ) (hf : AnalyticAt ℂ f b)
    (hq : ∀ᶠ t in 𝓝 b, eval ![t, f t] q = 0) (hg : AnalyticAt ℂ g b) (hn : g b ≠ 0)
    (hd : ∀ᶠ t in 𝓝 b, eval ![t, f t] (pderiv 1 q) = (t-b)^n * g t) :
    ∃ (p r : Poly) (v : ℂ → ℂ), Branch p b (v b) v ∧ eval ![b, v b] (pderiv 1 p) ≠ 0 ∧
      ∀ᶠ t in 𝓝 b, f t = eval ![t, v t] r := by
  induction n generalizing f q with
  | zero =>
    exact ⟨q, X 1, f, ⟨hf, rfl, hq⟩, by simpa [hd.self_of_nhds] using hn, by simp⟩
  | succ n ih =>
    obtain ⟨u, hu, hf'⟩ := factor_linear hf
    obtain ⟨s, hs⟩ := blowup hf hq (by simp [hd.self_of_nhds])
    have he : ∀ᶠ t in 𝓝[≠] b, eval ![t, u t] s = 0 ∧
        eval ![t, u t] (pderiv 1 s) = (t-b)^n*g t := by
      filter_upwards [self_mem_nhdsWithin, (hq.and (hd.and hf')).filter_mono nhdsWithin_le_nhds]
        with t ht hh
      obtain ⟨h₁, h₂, h₃⟩ := hh
      rw [h₃, (hs _ _).1] at h₁
      rw [h₃, (hs _ _).2, pow_succ', mul_assoc] at h₂
      exact ⟨(mul_eq_zero.mp h₁).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr ht)),
        mul_left_cancel₀ (sub_ne_zero.mpr ht) h₂⟩
    have h₁ := ((analytic_eval_pair s analyticAt_id hu).frequently_eq_iff_eventually_eq
      analyticAt_const).mp (he.mono fun _ h => h.1).frequently
    have h₂ := ((analytic_eval_pair (pderiv 1 s) analyticAt_id hu).frequently_eq_iff_eventually_eq
      (((analyticAt_id.sub analyticAt_const).pow n).mul hg)).mp (he.mono fun _ h => h.2).frequently
    obtain ⟨p, r, v, hv, hr, he⟩ := ih hu h₁ h₂
    refine ⟨p, C (f b) + (X 0 - C b)*r, v, hv, hr, ?_⟩
    filter_upwards [he, hf'] with t ht ha
    simp [←ht, ha]

theorem resolve_branch (hf : AnalyticAt ℂ f b) (hq : ∀ᶠ t in 𝓝 b, eval ![t, f t] q = 0)
    (hd : ∃ᶠ t in 𝓝 b, eval ![t, f t] (pderiv 1 q) ≠ 0) :
    ∃ (p r : Poly) (v : ℂ → ℂ), Branch p b (v b) v ∧ eval ![b, v b] (pderiv 1 p) ≠ 0 ∧
      ∀ᶠ t in 𝓝 b, f t = eval ![t, v t] r := by
  have ha := analytic_eval_pair (pderiv 1 q) analyticAt_id hf
  obtain ⟨g, hg, hn, he⟩ := ha.analyticOrderAt_ne_top.mp (mt analyticOrderAt_eq_top.mp (not_eventually.mpr hd))
  exact resolve_of_order _ hf hq hg hn he

end
end ZilberPink.PlaneBranch

/-! A simple plane branch with a polynomial readout in the target line. -/

namespace ZilberPink.RiemannCover
open PathCover MvPolynomial PlaneBranch
noncomputable section
variable {P Q : Finset ℂ} {x x' x'' : punctured P} {y y' y'' : punctured Q} {a a' a'' : ℂ}

def DecoratedPath (q r : Poly) (γ : Path x x') (δ : Path y y') (ν : Path a a') : Prop :=
  ∀ t, eval ![(γ t).val, ν t] q = 0 ∧ eval ![(γ t).val, ν t] (pderiv 1 q) ≠ 0 ∧
    (δ t).val = eval ![(γ t).val, ν t] r

def Decorated (q r : Poly) (a : ℂ) (g : Loops x) (w : Loops y) : Prop :=
  ∃ (γ : Path x x) (δ : Path y y) (ν : Path a a),
    FundamentalGroup.fromPath (.mk γ) = g ∧ FundamentalGroup.fromPath (.mk δ) = w ∧
    DecoratedPath q r γ δ ν

variable {q r : Poly} {s : Path x x'} {t : Path y y'} {u : Path a a'} {g : Loops x} {w : Loops y}

theorem DecoratedPath.symm (h : DecoratedPath q r s t u) : DecoratedPath q r s.symm t.symm u.symm :=
  fun i => h (unitInterval.symm i)

theorem DecoratedPath.trans {k : Path x' x''} {l : Path y' y''} {m : Path a' a''}
    (h : DecoratedPath q r s t u) (hh : DecoratedPath q r k l m) :
    DecoratedPath q r (s.trans k) (t.trans l) (u.trans m) := by
  intro i
  rw [Path.trans_apply, Path.trans_apply, Path.trans_apply]
  split
  · exact h _
  exact hh _

theorem Decorated.move (h : Decorated q r a g w) (hk : DecoratedPath q r s t u) :
    Decorated q r a' (changeLoops s g) (changeLoops t w) := by
  obtain ⟨γ, δ, ν, rfl, rfl, he⟩ := h
  exact ⟨_, _, _, rfl, rfl, hk.symm.trans (he.trans hk)⟩

theorem Decorated.pow (h : Decorated q r a g w) (n : ℕ) : Decorated q r a (g^n) (w^n) := by
  obtain ⟨γ, δ, ν, rfl, rfl, h⟩ := h
  induction n with
  | zero =>
    have he := h 0
    rw [Path.source, Path.source, Path.source] at he
    exact ⟨.refl _, .refl _, .refl _, rfl, rfl, fun _ => he⟩
  | succ n ih =>
    obtain ⟨s, t, u, hs, ht, hk⟩ := ih
    rw [pow_succ, pow_succ, ←hs, ←ht]
    exact ⟨γ.trans s, δ.trans t, ν.trans u, rfl, rfl, h.trans hk⟩

end
end ZilberPink.RiemannCover

/-! The lifted branch dominates the source line even at the selected mark. -/

namespace ZilberPink.PlaneBranch
open RiemannCover hiding zeros
open Coordinates AffineLine PlaneBranch MvPolynomial Set Filter PathCover
open private Sq zeros closed dense_of_visits from ZilberPink.PlaneBranchModel
open private finiteIndex_image from ZilberPink.MultisectionIndex
open private analytic_eval_pair from ZilberPink.TernaryRigidity.Branches
open scoped Topology
noncomputable section
variable {P Q : Finset ℂ} {x x' : punctured P} {y y' : punctured Q} {q r : Poly} {a a' : ℂ}

def DominantBranch (q r : Poly) (a : ℂ) (x : punctured P) (y : punctured Q) : Prop :=
  ∃ H : Subgroup (Loops x), H.FiniteIndex ∧ ∀ g ∈ H, ∃ w : Loops y, Decorated q r a g w

private theorem DominantBranch.move {γ : Path x x'} {δ : Path y y'} {ν : Path a a'}
    (h : DominantBranch q r a x y) (he : DecoratedPath q r γ δ ν) : DominantBranch q r a' x' y' := by
  obtain ⟨H, hi, hh⟩ := h
  letI := hi
  refine ⟨_, finiteIndex_image (changeLoops γ) (FundamentalGroup.fundamentalGroupMulEquivOfPath γ).surjective H, ?_⟩
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨w, hw⟩ := hh g hg
  exact ⟨_, hw.move he⟩

private def good (Q : Finset ℂ) (q r : Poly) (t u : ℂ) : Prop :=
  eval ![t, u] q = 0 ∧ eval ![t, u] (pderiv 1 q) ≠ 0 ∧ eval ![t, u] r ∉ Q

private theorem read_path (γ : Path x x') (ν : Path a a')
    (hs : y.val = eval ![x.val, a] r) (ht : y'.val = eval ![x'.val, a'] r)
    (h : ∀ i, good Q q r (γ i).val (ν i)) : ∃ δ : Path y y', DecoratedPath q r γ δ ν := by
  have hc : Continuous (fun i => eval ![(γ i).val, ν i] r) := by
    apply r.continuous_eval.comp
    refine continuous_pi fun j => ?_
    fin_cases j
    · exact continuous_subtype_val.comp γ.continuous
    · exact ν.continuous
  let δ : Path y y' :=
    { toFun := fun i => ⟨_, (h i).2.2⟩
      continuous_toFun := hc.subtype_mk _
      source' := Subtype.ext (by simp [hs])
      target' := Subtype.ext (by simp [ht]) }
  exact ⟨δ, fun i => ⟨(h i).1, (h i).2.1, rfl⟩⟩

private theorem from_model (B : ModelObj) (u : B.X → Space P) (v : B.X → Space ∅)
    (hu : B.M.RegularInCharts (model P) u) (hv : B.M.RegularInCharts (model ∅) v)
    (hd : DenseRange u) (hg : ∀ z, good Q q r (coord (u z)) (coord (v z))) (z : B.X)
    (hy : y.val = eval ![coord (u z), coord (v z)] r) :
    DominantBranch q r (coord (v z)) (planePoint (u z)) y := by
  let H := (hu.loops z).range
  haveI : H.FiniteIndex := hu.finiteIndex_of_denseRange (A:=B) (B:=ThreePointOptima.base P) hd (B.M.point z)
  let p := planeLoops (u z)
  refine ⟨H.map p, finiteIndex_image p (planeLoops_bijective _).2 H, ?_⟩
  rintro _ ⟨_, ⟨w, rfl⟩, hw⟩
  obtain ⟨t, ht⟩ := Path.Homotopic.Quotient.mk_surjective w.toPath
  change FundamentalGroup.fromPath (.mk t) = w at ht
  subst w
  let γ := (hu.onPath t).map (classicalLine P).symm.continuous
  let ν := ((hv.onPath t).map (classicalLine ∅).symm.continuous).map continuous_subtype_val
  obtain ⟨δ, he⟩ := read_path γ ν hy hy (fun i => hg (B.M.value (t i)))
  exact ⟨_, γ, δ, ν, hw, rfl, he⟩

private theorem frequent_dominant {f : ℂ → ℂ} {b : ℂ}
    (h : ∀ᶠ t in 𝓝 b, t ∉ P ∧ good Q q r t (f t)) :
    ∃ᶠ t in 𝓝 b, ∃ (u : punctured P) (v : punctured Q), u.val = t ∧
      v.val = eval ![t, f t] r ∧ DominantBranch q r (f t) u v := by
  classical
  let U := (zeros P ∅ (pderiv 1 q))ᶜ ∩ ⋂ c : ↥Q, (zeros P ∅ (r - C c.val))ᶜ
  have ho : IsOpen U := (closed _ _ _).isOpen_compl.inter (isOpen_iInter_of_finite fun _ => (closed _ _ _).isOpen_compl)
  have he (z : (Sq P ∅).X) : z ∈ zeros P ∅ q ∩ U ↔ good Q q r (coord z.fst) (coord z.snd) := by
    simp [U, zeros, good, sub_eq_zero]
  let x (t : ℂ) : (Sq P ∅).X :=
    ⟨if ht : b+t ∉ P then of (b+t) ht else of b h.self_of_nhds.1, of (f (b+t)) (by simp)⟩
  have ht : Tendsto (fun t : ℂ => b+t) (𝓝[≠] 0) (𝓝 b) := by
    simpa using ((continuous_const.add continuous_id : Continuous (fun t : ℂ => b+t)).tendsto 0).mono_left nhdsWithin_le_nhds
  have hx : ∀ᶠ t in 𝓝[≠] (0:ℂ), coord (x t).fst = b+t ∧ x t ∈ zeros P ∅ q ∩ U := by
    filter_upwards [ht.eventually h] with t hh
    have hi : coord (x t).fst = b+t := by simp [x, hh.1]
    exact ⟨hi, (he _).mpr (by rw [hi]; exact hh.2)⟩
  obtain ⟨Y, L, hL, hl⟩ := exists_frequent_piece (closed P ∅ q) ho (hx.mono fun _ h => h.2).frequently
  let u := fun z => (L.val z).fst
  let v := fun z => (L.val z).snd
  have hh := hl.and_eventually hx
  have hd : DenseRange u := dense_of_visits u (hh.mono fun _ ⟨⟨z, hz⟩, hk, _⟩ =>
    ⟨z, by simpa only [u, hz] using hk⟩)
  have hg z := (he _).mp (hL (mem_range_self z))
  apply ht.frequently
  refine hh.mono ?_
  rintro t ⟨⟨z, hz⟩, hk, _⟩
  have hu : coord (u z) = b+t := by simpa only [u, hz] using hk
  have hv : coord (v z) = f (b+t) := by simp only [v, hz]; rfl
  let y : punctured Q := ⟨_, (hg z).2.2⟩
  refine ⟨planePoint (u z), y, hu, ?_, ?_⟩
  · rw [←hv, ←hu]
  rw [←hv]
  exact from_model L.B u v (((model P).regular_fst (model ∅)).comp L.regular)
    (((model P).regular_snd (model ∅)).comp L.regular) hd hg z rfl

theorem dominant_branch {f : ℂ → ℂ} (hf : Branch q x.val a f) (hs : eval ![x.val, a] (pderiv 1 q) ≠ 0)
    (hr : y.val = eval ![x.val, a] r) : DominantBranch q r a x y := by
  have ha (p : Poly) := (analytic_eval_pair p analyticAt_id hf.analytic).continuousAt
  have h : ∀ᶠ t in 𝓝 x.val, t ∉ P ∧ good Q q r t (f t) := by
    filter_upwards [(isOpen_punctured P).eventually_mem x.property, hf.solves,
      (ha (pderiv 1 q)).eventually_ne (show eval ![x.val, f x.val] (pderiv 1 q) ≠ 0 by rwa [hf.value]),
      (ha r).eventually ((isOpen_punctured Q).mem_nhds (show eval ![x.val, f x.val] r ∈ punctured Q by rw [hf.value, ←hr]; exact y.property))]
      with t ht hq hd hy
    exact ⟨ht, hq, hd, hy⟩
  obtain ⟨s, hs, hb⟩ := Metric.mem_nhds_iff.mp (h.and hf.analytic.eventually_analyticAt)
  obtain ⟨t, ⟨u, v, rfl, hv, hd⟩, ht⟩ := ((frequent_dominant h).and_eventually (Metric.ball_mem_nhds _ hs)).exists
  obtain ⟨p, hp⟩ := ((convex_ball x.val s).isPathConnected ⟨_, ht⟩).joinedIn _ ht _ (Metric.mem_ball_self hs)
  let γ : Path u x := ⟨⟨fun i => ⟨_, (hb (hp i)).1.1⟩, p.continuous.subtype_mk _⟩,
    Subtype.ext p.source, Subtype.ext p.target⟩
  have hc : ContinuousOn f (Metric.ball x.val s) := fun _ h => (hb h).2.continuousAt.continuousWithinAt
  let ν : Path (f u.val) a := ⟨⟨_, hc.comp_continuous p.continuous hp⟩, congrArg f p.source, (congrArg f p.target).trans hf.value⟩
  obtain ⟨δ, he⟩ := read_path γ ν hv hr (fun i => (hb (hp i)).1.2)
  exact hd.move he

end
end ZilberPink.PlaneBranch

/-! Conjugating a branch on two finite covers while retaining its auxiliary coordinate. -/

namespace ZilberPink.RiemannCover.Model
open Coordinates AffineTest MvPolynomial PathCover Set
open private up up_eq down down_turn from ZilberPink.TraceCorrespondence.PairedLoops
noncomputable section
variable {P Q : Finset ℂ} {n m : ℕ} (M : Model P n) (N : Model Q m)
  [ConnectedSpace M.Ω] [ConnectedSpace N.Ω]

private theorem test_affine : Test M.F.affine := by
  classical
  let I := M.F.spec.asIdeal
  have ht : Test (PrimeChart.locus M.F.spec) := by
    obtain ⟨F, hF⟩ := finite_nonzero_tests (Subtype.val : I → MvPolynomial (Fin (n+1)) ℂ)
    have h : Test {v : Vec (n+1) | ∀ t : F, eval v t.val.val = 0} := Test.forall' fun t => Test.zero _
    convert h using 1
    ext v
    refine ⟨fun h t => h _ t.val.property, fun h p hp => ?_⟩
    by_contra hn
    obtain ⟨j, hj, hne⟩ := hF v ⟨p, hp⟩ hn
    exact hne (h ⟨j, hj⟩)
  exact ht.inter (Test.zero _).compl

private abbrev Keys (n m : ℕ) := Fin (n+1) ⊕ (Fin (m+1) ⊕ Unit)

private def encode (x : M.Ω) (y : N.Ω) (z : ℂ) : Keys n m → ℂ :=
  Sum.elim (M.F.pos x) (Sum.elim (N.F.pos y) (fun _ => z))

private def params (v : Keys n m → ℂ) := ![v (.inl 0), v (.inr (.inr ()))]

private def site (q r : PlaneBranch.Poly) : Set (Keys n m → ℂ) :=
  {v | v ∘ Sum.inl ∈ M.F.affine ∧ (fun i => v (.inr (.inl i))) ∈ N.F.affine ∧
    eval (params v) q = 0 ∧ eval (params v) (pderiv 1 q) ≠ 0 ∧ v (.inr (.inl 0)) = eval (params v) r}

private theorem test_site (q r : PlaneBranch.Poly) : Test (site M N q r) := by
  have h (p : PlaneBranch.Poly) : Expression (fun v : Keys n m → ℂ => eval (params v) p) := by
    apply Expression.polynomial
    intro i
    fin_cases i <;> exact Expression.proj _
  have h₁ : Test {v : Keys n m → ℂ | v ∘ Sum.inl ∈ M.F.affine} :=
    (test_affine M).preimage fun i => Expression.proj (Sum.inl i)
  have h₂ : Test {v : Keys n m → ℂ | (fun i => v (.inr (.inl i))) ∈ N.F.affine} :=
    (test_affine N).preimage fun i => Expression.proj (Sum.inr (Sum.inl i) : Keys n m)
  exact h₁.inter (h₂.inter ((Test.eq (h q) (Expression.const 0)).inter
    ((Test.eq (h (pderiv 1 q)) (Expression.const 0)).compl.inter
      (Test.eq (Expression.proj (.inr (.inl 0) : Keys n m)) (h r)))))

private theorem decode {x : punctured P} {u v : M.layer x} (f : unitInterval → Vec (n+1))
    (hc : Continuous f) (hm : ∀ i, f i ∈ M.F.affine)
    (ha : f 0 = M.F.pos u.val) (hb : f 1 = M.F.pos v.val) :
    ∃ γ : Path x x, M.permutes x (.fromPath (.mk γ)) u = v ∧ ∀ i, (γ i).val = f i 0 := by
  let k i := M.F.affineEquiv.symm ⟨f i, hm i⟩
  have hk i : M.F.pos (k i) = f i :=
    congrArg Subtype.val (M.F.affineEquiv.apply_symm_apply ⟨f i, hm i⟩)
  let p : Path u.val v.val := ⟨⟨k, M.F.affineEquiv.symm.continuous.comp (hc.subtype_mk _)⟩,
    M.F.pos_inj ((hk 0).trans ha), M.F.pos_inj ((hk 1).trans hb)⟩
  exact ⟨down M p, down_turn M p, fun i => congrFun (hk i) 0⟩

variable {M N} {S : Model P n} {T : Model Q m} {σ : ℂ ≃+* ℂ}
    (s : S.Conjugate σ M) (t : T.Conjugate σ N)
    {q r : PlaneBranch.Poly} {x : punctured P} {y : punctured Q} {a : ℂ}

theorem decorated_lift (hq : q.map σ.toRingHom = q) (hr : r.map σ.toRingHom = r) (ha : σ a = a)
    (hx : σ x.val = x.val) (hy : σ y.val = y.val) {g : Loops x} {w : Loops y}
    (h : Decorated q r a g w) (u : S.layer x) (v : T.layer y) :
    ∃ g' w', Decorated q r a g' w' ∧
      M.permutes x g' (s.lift hx u) = s.lift hx (S.permutes x g u) ∧
      N.permutes y w' (t.lift hy v) = t.lift hy (T.permutes y w v) := by
  obtain ⟨γ, δ, ν, rfl, rfl, h⟩ := h
  let f i := encode S T (up S u γ i) (up T v δ i) (ν i)
  have hc : Continuous f := by
    refine continuous_pi fun j => ?_
    rcases j with j|j|j
    · exact (continuous_apply j).comp (S.F.cont.comp (up S u γ).continuous)
    · exact (continuous_apply j).comp (T.F.cont.comp (up T v δ).continuous)
    · exact ν.continuous
  have hm : MapsTo (fun z => σ ∘ z) (range f) (site M N q r) := by
    rintro _ ⟨i, rfl⟩
    have hp (p : PlaneBranch.Poly) (he : p.map σ.toRingHom = p) :
        eval (params (σ ∘ f i)) p = σ (eval ![(γ i).val, ν i] p) := by
      have ht : params (σ ∘ f i) = σ.toRingHom ∘ ![(γ i).val, ν i] := by
        funext j
        fin_cases j
        · exact congrArg (fun z : punctured P => σ z.val) (up_eq S u γ i)
        · rfl
      rw [ht]
      have h' := MvPolynomial.map_eval σ.toRingHom ![(γ i).val, ν i] p
      rw [he] at h'
      exact h'.symm
    have hd : (pderiv 1 q).map σ.toRingHom = pderiv 1 q := by rw [←pderiv_map, hq]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · change σ ∘ S.F.pos _ ∈ M.F.affine
      rw [←s.pos]; exact M.F.pos_mem _
    · change σ ∘ T.F.pos _ ∈ N.F.affine
      rw [←t.pos]; exact N.F.pos_mem _
    · rw [hp _ hq, (h i).1, map_zero]
    · rw [hp _ hd]; exact (map_ne_zero _).mpr (h i).2.1
    · change σ (T.π (up T v δ i)).val = _
      rw [up_eq, hp _ hr, (h i).2.2]
  obtain ⟨k, hk⟩ := (test_site M N q r).joined_map σ (isPreconnected_range hc) hm
    (mem_range_self 0) (mem_range_self 1)
  let U := s.lift hx (S.permutes x (.fromPath (.mk γ)) u)
  let V := t.lift hy (T.permutes y (.fromPath (.mk δ)) v)
  obtain ⟨p, hp, hp'⟩ := decode M (u:=s.lift hx u) (v:=U) (fun i j => k i (.inl j))
    (continuous_pi fun j => (continuous_apply _).comp k.continuous) (fun i => (hk i).1)
    (by simp only [k.source, f, Path.source]; exact (s.pos _).symm)
    (by simp only [k.target, f, Path.target]; exact (s.pos _).symm)
  obtain ⟨l, hl, hl'⟩ := decode N (u:=t.lift hy v) (v:=V) (fun i j => k i (.inr (.inl j)))
    (continuous_pi fun j => (continuous_apply _).comp k.continuous) (fun i => (hk i).2.1)
    (by simp only [k.source, f, Path.source]; exact (t.pos _).symm)
    (by simp only [k.target, f, Path.target]; exact (t.pos _).symm)
  let hν : Path a a :=
    { toFun := fun i => k i (.inr (.inr ()))
      continuous_toFun := (continuous_apply _).comp k.continuous
      source' := by rw [k.source]; change σ (ν 0) = a; rw [ν.source, ha]
      target' := by rw [k.target]; change σ (ν 1) = a; rw [ν.target, ha] }
  refine ⟨_, _, ⟨p, l, hν, rfl, rfl, fun i => ?_⟩, hp, hl⟩
  rw [hp', hl']
  exact (hk i).2.2

end
end ZilberPink.RiemannCover.Model

/-!
## One finite set of parameters for all quotients of the marked pair

The auxiliary coordinate separates the chosen analytic branch at the mark.
Fixing it and the two equations suffices simultaneously on both finite covers.
-/

namespace ZilberPink.RiemannCover
open Set Filter PlaneBranch PathCover Trace
open private fixed_poly from ZilberPink.TraceCorrespondence.Transfer
open scoped Topology
noncomputable section
variable {P Q : Finset ℂ} {b : punctured P} {c : punctured Q} {q r : Poly} {a : ℂ}

theorem decorated_image {E : Set (Completed b × Completed c)}
    (σ : baseAut b) (τ : baseAut c) (e : σ.val = τ.val) (hq : q.map σ.val.toRingHom = q)
    (hr : r.map σ.val.toRingHom = r) (ha : σ.val a = a)
    (hc : IsClosed E) (he : ∀ (g : Loops b) (w : Loops c), Decorated q r a g w → (eta _ g, eta _ w) ∈ E)
    {g : Loops b} {w : Loops c} (hgw : Decorated q r a g w) :
    (profiniteAction b σ (eta _ g), profiniteAction c τ (eta _ w)) ∈ E := by
  rw [←hc.closure_eq]
  apply mem_closure_iff_nhds.mpr
  intro W hW
  obtain ⟨U, hU, V, hV, hsub⟩ := mem_nhds_prod_iff.mp hW
  obtain ⟨n, M, u, hM, pcM, hmu⟩ := exists_turn_nbhd _ hU
  obtain ⟨m, N, v, hN, pcN, hnv⟩ := exists_turn_nbhd _ hV
  letI := pcM
  letI := pcN
  obtain ⟨S, hS⟩ := hM (σ⁻¹).val (σ⁻¹).property.2
  obtain ⟨T, hT⟩ := hN (τ⁻¹).val (τ⁻¹).property.2
  obtain ⟨σ, hσ⟩ := σ
  obtain ⟨τ, hτ⟩ := τ
  change σ = τ at e
  subst τ
  let s : S.Conjugate σ M := hS.symm
  let t : T.Conjugate σ N := hT.symm
  obtain ⟨u, rfl⟩ := s.lift_surjective hσ.1 u
  obtain ⟨v, rfl⟩ := t.lift_surjective hτ.1 v
  obtain ⟨g', w', hp, hu, hv⟩ := Model.decorated_lift s t hq hr ha hσ.1 hτ.1 hgw u v
  have hx := matches_profiniteAction b ⟨σ, hσ⟩ (eta _ g) n S M s u
  have hy := matches_profiniteAction c ⟨σ, hτ⟩ (eta _ w) m T N t v
  rw [S.turn_eta] at hx
  rw [T.turn_eta] at hy
  exact ⟨(eta _ g', eta _ w'), hsub ⟨hmu _ (hu.trans hx), hnv _ (hv.trans hy)⟩, he _ _ hp⟩

theorem decorated_transport {v : ℂ → ℂ} (hf : Branch q b.val a v)
    (hs : MvPolynomial.eval ![b.val, a] (MvPolynomial.pderiv 1 q) ≠ 0)
    (hr : c.val = MvPolynomial.eval ![b.val, a] r)
    {E : Set (Completed b × Completed c)} (hc : IsClosed E)
    (he : ∀ (g : Loops b) (w : Loops c), Decorated q r a g w → (eta _ g, eta _ w) ∈ E) :
    ∃ H : Subgroup (Loops b), H.FiniteIndex ∧ ∀ᶠ σ in fixing b, ∀ τ : baseAut c, σ.val = τ.val →
      ∀ g ∈ H, ∃ w : Loops c,
        (eta _ g, eta _ w) ∈ E ∧ (profiniteAction b σ (eta _ g), profiniteAction c τ (eta _ w)) ∈ E := by
  obtain ⟨H, hi, hH⟩ := dominant_branch hf hs hr
  refine ⟨H, hi, insert a (q.coeffs ∪ r.coeffs), fun σ h τ e g hg => ?_⟩
  obtain ⟨w, hw⟩ := hH g hg
  exact ⟨w, he _ _ hw, decorated_image σ τ e (fixed_poly fun c hc => h c (by simp [hc]))
    (fixed_poly fun c hc => h c (by simp [hc])) (h a (by simp)) hc he hw⟩

end
end ZilberPink.RiemannCover

/-! ## Based loops in an algebraic graph with a ramified source parameter -/
namespace ZilberPink.RiemannCover
open PathCover MvPolynomial PlaneBranch Set Filter
noncomputable section
variable {P Q : Finset ℂ} {b : punctured P} {c : punctured Q}

def PowerLift (d : ℕ) (q r : Poly) (a : ℂ) (g : Loops b) (w : Loops c) : Prop :=
  ∃ (γ : Path b b) (δ : Path c c) (u : Path (0:ℂ) 0) (ν : Path a a),
    FundamentalGroup.fromPath (.mk γ) = g ∧ FundamentalGroup.fromPath (.mk δ) = w ∧
    ∀ t, (γ t).val = b.val + (u t)^d ∧ eval ![u t, ν t] q = 0 ∧
      eval ![u t, ν t] (pderiv 1 q) ≠ 0 ∧ (δ t).val = eval ![u t, ν t] r

end
end ZilberPink.RiemannCover

/-! The ramified power substitution has finite-index image on ordinary loops.
The completed map intertwines the arithmetic actions at the two source marks. -/

namespace ZilberPink.RiemannCover
open PathCover PlaneBranch Set Filter Trace Coordinates AffineLine
open private finiteIndex_image from ZilberPink.MultisectionIndex
noncomputable section
variable {P Q : Finset ℂ} {b : punctured P} {c : punctured Q}

theorem PlaneFunction.index_to (F : PlaneFunction P Q) (h : F.map b = c)
    (hd : DenseRange F.substitution.onModel) (H : Subgroup (Loops b)) [H.FiniteIndex] :
    (H.map (F.loopsTo h)).FiniteIndex := by
  subst c
  rw [F.loopsTo_rfl]
  let K := (F.substitution.regular.loops (mark b)).range
  haveI : K.FiniteIndex := F.substitution.regular.finiteIndex_of_denseRange
    (A:=ThreePointOptima.base P) (B:=ThreePointOptima.base Q) hd ((model P).point (mark b))
  let p := planeLoops (F.substitution.onModel (mark b))
  haveI : (K.map p).FiniteIndex := finiteIndex_image p (planeLoops_bijective _).2 K
  have hr : (F.loops b).range.FiniteIndex := by
    refine Subgroup.finiteIndex_of_le (H:=K.map p) ?_
    rintro _ ⟨_, ⟨w, rfl⟩, rfl⟩
    exact ⟨_, F.loops_plane b w⟩
  have hi : (H ⊔ (F.loops b).ker).FiniteIndex := Subgroup.finiteIndex_of_le le_sup_left
  constructor
  rw [Subgroup.index_map]
  exact mul_ne_zero hi.index_ne_zero hr.index_ne_zero

variable {d : ℕ}

private theorem power_source (b : punctured P) (hd : 0 < d) :
    ∃ (T : Finset ℂ) (F : PlaneFunction T P), 0 ∉ T ∧
      (∀ z, F.val z = b.val + z^d) ∧ DenseRange F.substitution.onModel ∧
      ∀ σ : baseAut b, F.Fixed σ.val ∧ ∀ z, z ∈ T ↔ σ.val z ∈ T := by
  let f := Polynomial.C b.val + Polynomial.X ^ d
  have he (z) : f.eval z = b.val + z^d := by simp [f]
  let T := P.biUnion fun p => (f - Polynomial.C p).roots.toFinset
  have hm (z) : z ∈ T ↔ b.val + z^d ∈ P := by
    have hh (p) (hp : p ∈ P) : f - Polynomial.C p ≠ 0 := by
      intro h
      have ht := congrArg (Polynomial.eval (0:ℂ)) h
      simp only [Polynomial.eval_sub, he, zero_pow hd.ne', add_zero, Polynomial.eval_C, Polynomial.eval_zero, sub_eq_zero] at ht
      exact b.property (ht.symm ▸ hp)
    simp only [T, Finset.mem_biUnion, Multiset.mem_toFinset]
    constructor
    · rintro ⟨p, hp, h⟩
      rw [Polynomial.mem_roots (hh p hp), Polynomial.IsRoot, Polynomial.eval_sub, he, Polynomial.eval_C, sub_eq_zero] at h
      rwa [h]
    intro h
    exact ⟨_, h, (Polynomial.mem_roots (hh _ h)).mpr (by simp [Polynomial.IsRoot, he])⟩
  let F : PlaneFunction T P := ⟨f, 1, by simp, fun z hz => by simpa [he] using (hm z).not.mp hz⟩
  have hf (z) : F.val z = b.val + z^d := by simp [F, PlaneFunction.val, he]
  refine ⟨T, F, by rw [hm, zero_pow hd.ne', add_zero]; exact b.property, hf, ?_, ?_⟩
  · apply Function.Surjective.denseRange
    intro y
    obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (AffineLine.coord y - b.val) hd
    have h : b.val + z^d = AffineLine.coord y := by rw [hz, add_sub_cancel]
    have hn : z ∉ T := by rw [hm, h]; exact coord_notMem y
    refine ⟨of z hn, coord_injective ?_⟩
    rw [Fuchsian.LineSubstitution.onModel, coord_of, coord_of]
    exact (hf z).trans h
  intro σ
  refine ⟨⟨fun z => by simp [F, he, σ.property.1], by simp [F]⟩, fun z => ?_⟩
  rw [hm, hm, σ.property.2 (b.val + z^d), map_add, map_pow, σ.property.1]

theorem power_transport {q r : Poly} {a : ℂ} {v : ℂ → ℂ} (hd : 0 < d)
    (hf : Branch q (0:ℂ) a v) (hs : MvPolynomial.eval ![0, a] (MvPolynomial.pderiv 1 q) ≠ 0)
    (hr : c.val = MvPolynomial.eval ![0, a] r)
    {E : Set (Completed b × Completed c)} (hc : IsClosed E)
    (he : ∀ (g : Loops b) (w : Loops c), PowerLift d q r a g w → (eta _ g, eta _ w) ∈ E) :
    ∃ H : Subgroup (Loops b), H.FiniteIndex ∧ ∀ᶠ σ in fixing b, ∀ τ : baseAut c, σ.val = τ.val →
      ∀ g ∈ H, ∃ w : Loops c,
        (eta _ g, eta _ w) ∈ E ∧ (profiniteAction b σ (eta _ g), profiniteAction c τ (eta _ w)) ∈ E := by
  obtain ⟨T, F, hT, hF, hdense, hfix⟩ := power_source b hd
  let x : punctured T := ⟨0, hT⟩
  have hx : F.map x = b := Subtype.ext (by change F.val 0 = b.val; simp [hF, hd.ne'])
  let E' : Set (Completed x × Completed c) := (fun p => (F.completedTo hx p.1, p.2)) ⁻¹' E
  have hc' : IsClosed E' := hc.preimage (((completedMap_continuous _).comp continuous_fst).prodMk continuous_snd)
  have he' (u : Loops x) (w : Loops c) (h : Decorated q r a u w) : (eta _ u, eta _ w) ∈ E' := by
    change (completedMap _ (eta _ u), eta _ w) ∈ E
    rw [completedMap_eta]
    apply he
    obtain ⟨γ, δ, ν, rfl, rfl, h⟩ := h
    refine ⟨(γ.map F.map.continuous).cast hx.symm hx.symm, δ, γ.map continuous_subtype_val, ν, ?_, rfl,
      fun t => ⟨hF _, h t⟩⟩
    exact (FundamentalGroup.mapOfEq_apply F.map hx γ).symm
  obtain ⟨H, hi, U, hU⟩ := decorated_transport (b:=x) hf hs hr hc' he'
  letI := hi
  refine ⟨H.map (F.loopsTo hx), F.index_to hx hdense H, U, ?_⟩
  rintro σ hσ τ e _ ⟨u, hu, rfl⟩
  let s : baseAut x := ⟨σ.val, map_zero _, (hfix σ).2⟩
  obtain ⟨w, h, h'⟩ := hU s hσ τ e u hu
  change (F.completedTo hx (eta _ u), eta _ w) ∈ E at h
  change (F.completedTo hx (profiniteAction x s (eta _ u)), _) ∈ E at h'
  rw [F.naturalTo hx s σ rfl (hfix σ).1] at h'
  simp only [PlaneFunction.completedTo, completedMap_eta] at h h'
  exact ⟨w, h, h'⟩

end
end ZilberPink.RiemannCover
