import ZilberPink.FilteredLie.Presentation

/-!
# Comparison with a logarithmic frame on a rigid curve
-/

/-!
## Pullbacks of filtered Lie connections to a curve

Horizontal sections satisfy the equation with the opposite sign
from the equation for the frame. Rigidity at one ordinary point
is tested in its flat marking.
-/

namespace ZilberPink.Coordinates.Descent
open Filter Matrix AffinePrincipal PlaneVariation
open scoped Topology
noncomputable section
variable {d r : ℕ} {p : PrimeChart.Pol d}

/-- Equation for horizontal sections along a parametrized curve. -/
def Chart.pullEquation (B : Chart d r) (g : ℂ → Vec d) (t : ℂ) : Mat r :=
  -(∑ k, deriv (fun z => g z k) t • B.K (g t) k)

/-- Triviality of the group of flat filtered automorphism germs
preserving the bilinear operation. -/
def CurveRigidAt (V : Variation (model p) r) (J : Operation r) (f : ℂ → part p) (x : ℂ) : Prop :=
  ∀ E : Mat r, E.det ≠ 0 → MapsBracket J J E →
    (∀ᶠ t in 𝓝 x, E ∈ parabolic V.label (V.H (f x) (f t))) → E = 1

end
end ZilberPink.Coordinates.Descent

/-!
## Rational curves in affine coordinates
-/

namespace ZilberPink.Coordinates.Descent
open Filter Matrix AffinePrincipal PlaneVariation Fuchsian FlagJets.Recenter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {d r : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0} {P : Finset ℂ}
    {f : ℂ → part p} {g : ℂ → Vec d} {J : Operation r} {V : Variation (model p) r}

/-- The absolute coordinate of the line. -/
abbrev lineCoord (x : ℂ) : Vec 1 := fun _ => x

@[simp] theorem lineCoord_zero_index (z : Vec 1) : lineCoord (z 0) = z :=
  funext fun i => congrArg z (Subsingleton.elim _ i)

theorem lineCoord_analytic (x : ℂ) : AnalyticAt ℂ lineCoord x :=
  analyticAt_pi_iff.mpr fun _ => analyticAt_id

/-- Complex rational functions regular on the punctured plane. -/
def RationalCoordinates (P : Finset ℂ) (g : ℂ → Vec d) : Prop :=
  ∀ k, ∃ a b : Polynomial ℂ, ∀ t ∉ P, b.eval t ≠ 0 ∧ g t k = a.eval t / b.eval t

theorem RationalCoordinates.analytic (hg : RationalCoordinates P g) {t : ℂ} (ht : t ∉ P) :
    AnalyticAt ℂ g t := by
  refine analyticAt_pi_iff.mpr fun k => ?_
  obtain ⟨a, b, h⟩ := hg k
  have ha (q : Polynomial ℂ) : AnalyticAt ℂ (fun z => q.eval z) t := analyticAt_id.aeval_polynomial q
  exact ((ha a).div (ha b) (h t ht).1).congr
    ((P.finite_toSet.isClosed.isOpen_compl.eventually_mem ht).mono fun s hs => (h s hs).2.symm)

theorem RationalCoordinates.regularInCharts (hg : RationalCoordinates P g)
    (hc : ∀ t ∉ P, coord (f t) = g t) :
    (AffineLine.model P).RegularInCharts (model p) (f ∘ AffineLine.coord) := by
  choose a b h using hg
  let pol : Polynomial ℂ →+* PrimeChart.Pol 2 :=
    Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 1)
  have he (x : AffineLine.Space P) : (MvPolynomial.eval ((AffineLine.model P).chart 0 x)).comp pol =
      Polynomial.evalRingHom (AffineLine.coord x) := by
    rw [AffineLine.chart_zero]
    ext <;> simp [pol]
  have he' (x) (q) : MvPolynomial.eval ((AffineLine.model P).chart 0 x) (pol q) =
      q.eval (AffineLine.coord x) := DFunLike.congr_fun (he x) q
  intro x
  refine ⟨Set.univ, 0, 0, Fin.cons 1 (pol ∘ a), Fin.cons 1 (pol ∘ b),
    isOpen_univ, Set.mem_univ _, fun y _ => ⟨by simp, nonzero _ _, fun i => ?_⟩⟩
  induction i using Fin.cases with
  | zero =>
      simp only [Fin.cons_zero, map_one, div_one]
      exact ⟨one_ne_zero, div_self (nonzero p _)⟩
  | succ k =>
      simp only [Fin.cons_succ, Function.comp_apply, he']
      have ht := AffineLine.coord_notMem y
      exact ⟨(h k _ ht).1, (congrFun (hc _ ht) k).trans (h k _ ht).2⟩

theorem RationalCoordinates.curve (hg : RationalCoordinates P g)
    (hc : ∀ t ∉ P, coord (f t) = g t) : Curve (model p) P f := by
  intro t ht
  apply ((hg.regularInCharts hc).holomorphicCurveAt (line_curve _ t ht)).congr
  filter_upwards [P.finite_toSet.isClosed.isOpen_compl.eventually_mem ht] with u hu
  simp only [Function.comp_apply, coord_line hu]

/-- Differentiate the realized frame in the curve parameter. -/
theorem presented_deriv {a : Fin r → ℤ} {A H : Vec d → Mat r} {B : Chart d r} {t : ℂ}
    (h : PresentedAt a J H A B (g t)) (hg : AnalyticAt ℂ g t) :
    HasDerivAt (fun s => A (g s)) (A (g t) * -B.pullEquation g t) t := by
  have ha : AnalyticAt ℂ (fun s => A (g s)) t :=
    analytic_entries fun i j => (h.analytic i j).comp hg
  let v := fun k => deriv (fun z => g z k) t
  have hd : HasDerivAt g v t :=
    hasDerivAt_pi.mpr fun k => (analyticAt_pi_iff.mp hg k).differentiableAt.hasDerivAt
  have he : derivativeAt A (g t) v = A (g t) * -B.pullEquation g t := by
    have hv : v = ∑ k, v k • Pi.single k (1 : ℂ) := by ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => arg 2; rw [hv]
    simp only [map_sum, map_smul, h.ode, Chart.pullEquation, neg_neg, Finset.mul_sum, mul_smul_comm, v]
  refine ha.differentiableAt.hasDerivAt.congr_deriv ?_
  rw [← he]
  ext i j
  exact ((LogDegree.entry i j).hasFDerivAt.comp_hasDerivAt t ha.differentiableAt.hasDerivAt).unique
    ((h.analytic i j).differentiableAt.hasFDerivAt.comp_hasDerivAt t hd)

theorem CurveRigidAt.propagate (hj : J.Flat V) (hg : RationalCoordinates P g)
    (hc : ∀ t ∉ P, coord (f t) = g t) {s t : ℂ} (hs : s ∉ P) (ht : t ∉ P)
    (hr : CurveRigidAt V J f s) : CurveRigidAt V J f t := by
  let h := hg.regularInCharts hc
  let W := V.pullback h
  let a := line P t
  let b := line P s
  intro E hE hJ hF
  have ha : W.FlatFlagGerm a a E := by
    change (AffineLine.model P).Near a
      (fun z => E ∈ parabolic V.label (V.H (f (AffineLine.coord a)) (f (AffineLine.coord z))))
    rw [show AffineLine.coord a = t from coord_line ht]
    apply SpinSquare.near_coord (B := fun z => E ∈ parabolic V.label (V.H (f t) (f z)))
    rwa [show AffineLine.coord a = t from coord_line ht]
  obtain ⟨γ, _⟩ := W.exists_referenceTransport b a
  let e := W.transportChange γ
  have hb := (W.flatFlagGerm_along (AffineLine.smooth P) γ E).mp ha
  have hh : ∀ᶠ z in 𝓝 s, e.act E ∈ parabolic V.label (V.H (f s) (f z)) := by
    filter_upwards [(line_curve P).near hs hb, P.finite_toSet.isClosed.isOpen_compl.eventually_mem hs]
      with z hz hn
    change e.act E ∈ parabolic V.label (V.H (f (AffineLine.coord (line P s))) (f (AffineLine.coord (line P z)))) at hz
    rwa [coord_line hs, coord_line hn] at hz
  have he : MapsBracket J J e.l := by
    unfold e W
    rw [V.pullback_transportChange h]
    exact hj _
  have he' : e.act E = e.l * E * e.l⁻¹ := by rw [inv_eq_right_inv e.lv]; rfl
  rw [he'] at hh
  have hi := hr _ (mul_det (mul_det e.det_left_ne_zero hE) (inv_det e.det_left_ne_zero))
    ((he.mul hJ).mul (he.inv e.det_left_ne_zero)) hh
  have hu := isUnit_iff_ne_zero.mpr e.det_left_ne_zero
  simpa only [mul_assoc, nonsing_inv_mul_cancel_left _ _ hu, nonsing_inv_mul _ hu, mul_one, one_mul]
    using congrArg (fun X : Mat r => e.l⁻¹ * X * e.l) hi

end
end ZilberPink.Coordinates.Descent

/-!
## Rigidity and rationality of the comparison with logarithmic frames

A countable field suffices for all the coefficients of a rational
system on a punctured line, even for complex punctures. At any
ordinary point, automorphisms fixing this field and the point fix
the Taylor coefficients in the frame normalized there.
-/

namespace ZilberPink.Coordinates.Descent
open Filter Matrix AffinePrincipal PlaneVariation FlagJets FlagJets.Recenter FrameConjugate Fuchsian
open private Linked Link Linked.div Linked.congr Linked.jet Link.mul Link.solution
  link_center link_fixed related_sum linked_eval from ZilberPink.FilteredLie.Presentation
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {d r : ℕ} {σ : ℂ ≃+* ℂ} {x : ℂ} {A B : ℂ → Mat r} {P : Finset ℂ}

private theorem link_poly (p : Polynomial ℂ) (h : ∀ m, σ (p.coeff m) = p.coeff m)
    (hx : σ x = x) : Linked σ (fun t => p.eval (x+t)) (fun t => p.eval (x+t)) := by
  intro n
  have he : Related σ n (fun t => x+t) (fun t => x+t) := by
    simpa only [hx] using (Related.const (σ := σ) (n := n) x).add Related.id
  have hp : p.map σ.toRingHom = p := by ext m; rw [Polynomial.coeff_map]; exact h m
  suffices hh : ∀ q : Polynomial ℂ,
      Related σ n (fun t => q.eval (x+t)) (fun t => (q.map σ.toRingHom).eval (x+t)) by
    simpa only [hp] using hh p
  intro q
  induction q using Polynomial.induction_on' with
  | add q s hq hs => simpa only [Polynomial.map_add, Polynomial.eval_add] using hq.add hs
  | monomial i c =>
      simpa only [Polynomial.map_monomial, Polynomial.eval_monomial] using (Related.const c).mul (he.pow i)

open Cardinal in
private theorem exists_link_field {D : FilteredLine.Data r} (h : FilteredLine.RationalInParameter P D)
    {g : ℂ → Vec d} (hg : RationalCoordinates P g) :
    ∃ K : IntermediateField ℚ ℂ, Countable K ∧ algebraicClosure ℚ ℂ ≤ K ∧
      ∀ (x : ℂ), x ∉ P → ∀ (σ : ℂ ≃+* ℂ), (∀ a ∈ K, σ a = a) → σ x = x →
        (∀ k, Linked σ (fun t => g (x+t) k) (fun t => g (x+t) k)) ∧
        (∀ i, Link σ (fun t => D i (x+t)) (fun t => D i (x+t))) := by
  choose m q hq using h
  let b i := (polePolynomial P) ^ m i
  let f : Option (Fin r) × Option (Fin r × Fin r) × ℕ → ℂ :=
    fun ⟨i, k, l⟩ => (k.elim (b i) (fun t => q i t.1 t.2)).coeff l
  choose u v hu using hg
  let b' : Fin d × Bool × ℕ → ℂ := fun ⟨k, w, l⟩ => (cond w (u k) (v k)).coeff l
  let S := (algebraicClosure ℚ ℂ : Set ℂ) ∪ (Set.range f ∪ Set.range b')
  have hs : S.Countable := ((Algebraic.countable ℚ ℂ).mono
    (show (algebraicClosure ℚ ℂ : Set ℂ) ⊆ _ from fun _ h => mem_algebraicClosure_iff.mp h)).union
    ((Set.countable_range f).union (Set.countable_range b'))
  let K := IntermediateField.adjoin ℚ S
  letI : Countable S := hs.to_subtype
  have hk : Countable K := mk_le_aleph0_iff.mp ((IntermediateField.cardinalMk_adjoin_le ℚ S).trans
    (max_le (max_le mk_le_aleph0 mk_le_aleph0) le_rfl))
  have hsub : S ⊆ K := IntermediateField.subset_adjoin ℚ S
  refine ⟨K, hk, fun _ h => hsub (.inl h), fun x hx σ hσ he => ?_⟩
  have hn' := (FilteredLine.LineJet.translate x).eventually (P.finite_toSet.isClosed.isOpen_compl.eventually_mem hx)
  constructor
  · intro k
    have hf l := hσ _ (hsub (.inr (.inr (Set.mem_range_self l))))
    have h₁ := link_poly (u k) (fun l => hf (k, true, l)) he
    have h₂ := link_poly (v k) (fun l => hf (k, false, l)) he
    have hn : (v k).eval (x+0) ≠ 0 := by rw [add_zero]; exact (hu k x hx).1
    have hr := hn'.mono fun t ht => (hu k (x+t) ht).2.symm
    exact Linked.congr (Linked.div h₁ h₂ hn) hr hr
  intro i j k
  have hf l := hσ _ (hsub (.inr (.inl (Set.mem_range_self l))))
  have hb : ∀ t, (b i).eval t = poles P t ^ m i := by
    simp only [b, Polynomial.eval_pow, eval_polePolynomial, implies_true]
  have h₁ := link_poly (q i j k) (fun l => hf (i, some (j, k), l)) he
  have h₂ := link_poly (b i) (fun l => hf (i, none, l)) he
  have hn : (b i).eval (x+0) ≠ 0 := by rw [add_zero, hb]; exact pow_ne_zero _ ((poles_ne_zero _ _).mpr hx)
  have hr : (fun t => (q i j k).eval (x+t) / (b i).eval (x+t)) =ᶠ[𝓝 0] (fun t => D i (x+t) j k) := by
    filter_upwards [hn'] with t ht
    rw [hq i _ ht j k, hb]
  exact Linked.congr (Linked.div h₁ h₂ hn) hr hr

private theorem upper_link {a : Fin r → ℤ} (h : Link σ A B)
    (hu : ∀ᶠ t in 𝓝 0, FilteredLine.upper a (A t)) : ∀ᶠ t in 𝓝 0, FilteredLine.upper a (B t) := by
  apply eventually_all.mpr
  intro i
  apply eventually_all.mpr
  intro j
  by_cases hij : a i < a j
  · have he : (fun t => A t i j) =ᶠ[𝓝 0] fun _ => 0 := hu.mono fun _ h => h i j hij
    have ht := FilteredLine.DifferentialTests.germ_zero (h i j 0).second (fun n => by
      rw [← Linked.jet (h i j) n, he.iteratedDeriv_eq]
      simp)
    exact ht.mono fun _ h _ => h
  exact .of_forall fun _ h => (hij h).elim

private theorem bracket_link {U : FilteredLine.Data r}
    (h : ∀ i, Link σ (fun t => U i (x+t)) (fun t => U i (x+t))) (v w : Vec r) :
    σ ∘ FilteredLine.bracket U x v w = FilteredLine.bracket U x (σ ∘ v) (σ ∘ w) := by
  have he (k i j) : σ (U k x i j) = U k x i j := by simpa using Linked.jet (h k i j) 0
  funext i
  simp only [FilteredLine.bracket, Function.comp_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mulVec, dotProduct, map_sum, map_mul, he]

private theorem bracket_conjugate {b c : Vec r → Vec r → Vec r} {M : Mat r}
    (hb : ∀ v w, σ ∘ b v w = b (σ ∘ v) (σ ∘ w)) (hc : ∀ v w, σ ∘ c v w = c (σ ∘ v) (σ ∘ w))
    (h : BracketMap M b c) : BracketMap (M.map σ) b c := by
  have hm (v : Vec r) : (M.map σ).mulVec (σ ∘ v) = σ ∘ M.mulVec v :=
    funext fun i => (σ.toRingHom.map_mulVec M v i).symm
  have hs : Function.Surjective (fun v : Vec r => σ ∘ v) := fun v =>
    ⟨σ.symm ∘ v, funext fun _ => σ.apply_symm_apply _⟩
  intro v w
  obtain ⟨v, rfl⟩ := hs v
  obtain ⟨w, rfl⟩ := hs w
  rw [← hb, hm, h, hc, hm, hm]

private theorem chart_product {d : ℕ} {C : Chart d r} {z : Vec d} (hs : C.toFractions.Fixed σ)
    (hz : σ ∘ z = z) (v w : Vec r) :
    σ ∘ product (C.J z) v w = product (C.J z) (σ ∘ v) (σ ∘ w) := by
  unfold product
  rw [← C.J_conjugate hs hz v]
  exact funext fun i => σ.toRingHom.map_mulVec _ _ i

open scoped Matrix.Norms.Frobenius in
private theorem native_link {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {f : ℂ → X} {V : Variation M r} {hf : Curve M P f} (F : Global V hf)
    (hx : x ∉ P) (h : Link σ (fun t => F.connection (x+t)) (fun t => F.connection (x+t))) :
    let L := fun t => F.C (f x) (x+t) * (F.C (f x) x)⁻¹
    Link σ L L := by
  intro L
  have hi : x ∈ V.nativeChart P f (f x) := ⟨hx, V.covers _⟩
  have h₀ : L 0 = 1 := by
    unfold L
    rw [add_zero, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (F.C_det hi))]
  have ha : AnalyticAt ℂ L 0 :=
    ((frobenius_analytic (F.C_analytic hi)).comp_of_eq (analyticAt_const.add analyticAt_id)
      (add_zero x)).fun_mul analyticAt_const
  have he (i j) : AnalyticAt ℂ (fun t => L t i j) 0 :=
    ((LogDegree.entry i j).analyticAt _).comp ha
  have hh : Adjacent.Solves (fun t => F.connection (x+t)) L := by
    intro i j
    filter_upwards [(FilteredLine.LineJet.translate x).eventually
      ((V.nativeChart_open hf _).eventually_mem hi)] with t ht
    have hd := ((F.equation ht).scomp t ((hasDerivAt_id' t).const_add x)).mul_const (F.C (f x) x)⁻¹
    simp only [one_smul, mul_assoc] at hd
    exact ((LogDegree.entry i j).hasFDerivAt.comp_hasDerivAt t hd).deriv
  exact Link.solution h he he hh hh (by rw [h₀]; exact map_one σ.toRingHom.mapMatrix)

private theorem link_deriv {g : ℂ → ℂ} (h : Linked σ (fun t => g (x+t)) (fun t => g (x+t))) :
    Linked σ (fun t => deriv g (x+t)) (fun t => deriv g (x+t)) := by
  have he : (fun t => deriv g (x+t)) = deriv (fun t => g (x+t)) :=
    funext fun t => (DFunLike.congr_fun (fderiv_comp_add_left (𝕜 := ℂ) (f := g) (x := t) x) 1).symm
  rw [he]
  intro n
  refine related_iff.mpr ⟨(h n).first.deriv, (h n).second.deriv, fun i hi => ?_⟩
  simpa only [iteratedDeriv_succ'] using (Linked.jet h (i+1)).symm

private theorem frame_curve {a : Fin r → ℤ} {J : Operation r} {H A : Vec d → Mat r} {B : Chart d r}
    {g : ℂ → Vec d} (hg : AnalyticAt ℂ g x)
    (h : ∀ᶠ t in 𝓝 (g x), PresentedAt a J H A B t)
    (hb : B.toFractions.Fixed σ) (hc : ∀ i, Linked σ (fun t => g (x+t) i) (fun t => g (x+t) i)) :
    let W := fun t => (A (g x))⁻¹ * A (g (x+t)) * B.S (g (x+t))
    Link σ W W := by
  let R := fun t => (A (g x))⁻¹ * A (g (x+t))
  let C := fun t => -B.pullEquation g (x+t)
  have hf (l : Slots d r) : Linked σ (fun t => B.eval (g (x+t)) l) (fun t => B.eval (g (x+t)) l) :=
    Linked.div (linked_eval hc (algebraMap _ ℂ) (B.num l) (hb.2 l))
      (linked_eval hc (algebraMap _ ℂ) B.den hb.1) (by rw [add_zero]; exact h.self_of_nhds.mem.1)
  have hd : Link σ (fun t => (C t)ᵀ) (fun t => (C t)ᵀ) := by
    intro i j n
    have ht := related_sum (fun k =>
      (link_deriv (g := fun t => g t k) (hc k) n).mul (hf (.inr (.inl k), j, i) n)) Finset.univ
    simpa only [C, Chart.pullEquation, neg_neg, transpose_apply, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul, Chart.K] using ht
  have h₀ : R 0 = 1 := by
    unfold R
    rw [add_zero, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.self_of_nhds.det)]
  have ha : AnalyticAt ℂ R 0 := by
    have hu : AnalyticAt ℂ (fun t => A (g t)) x :=
      analytic_entries fun i j => (h.self_of_nhds.analytic i j).comp hg
    exact analyticAt_const.fun_mul (hu.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero x))
  have he i j : AnalyticAt ℂ (fun t => R t j i) 0 := ((LogDegree.entry j i).analyticAt _).comp ha
  have ho : Adjacent.Solves (fun t => (C t)ᵀ) (fun t => (R t)ᵀ) := by
    intro i j
    filter_upwards [(FilteredLine.LineJet.translate x).eventually
      ((hg.continuousAt.eventually h).and hg.eventually_analyticAt)] with t ht
    have hh := ((presented_deriv ht.1 ht.2).scomp t ((hasDerivAt_id' t).const_add x)).const_mul (A (g x))⁻¹
    simp only [one_smul, ← mul_assoc] at hh
    rw [← transpose_mul]
    exact ((LogDegree.entry j i).hasFDerivAt.comp_hasDerivAt t hh).deriv
  have h₁ : ((R 0)ᵀ).map σ = (R 0)ᵀ := by rw [h₀, transpose_one]; exact map_one σ.toRingHom.mapMatrix
  have hr := Link.solution hd (F := fun t => (R t)ᵀ) (G := fun t => (R t)ᵀ) he he ho ho h₁
  exact Link.mul (show Link σ R R from fun i j => hr j i) (fun i j => hf (.inl (), i, j))

private theorem maps_of_product {J K : Operation r} {M : Mat r} (h : BracketMap M (product K) (product J)) :
    MapsBracket J K M := by
  intro v
  apply Matrix.ext_iff_mulVec.mpr
  intro w
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  exact (h v w).symm

private theorem maps_product {J K : Operation r} {M : Mat r} (h : MapsBracket J K M) :
    BracketMap M (product K) (product J) := by
  intro v w
  unfold product
  rw [mulVec_mulVec, mulVec_mulVec, h]

variable {p : PrimeChart.Pol d} {hp : p ≠ 0} {V : Variation (obj p hp).M r} {J : Operation r}
    {f : ℂ → part p} {g : ℂ → Vec d} {hf : Curve (model p) P f} (F : Global V hf)

set_option maxHeartbeats 1200000 in
private theorem gauge_fixed (hj : J.Flat V) (hi : CurveRigidAt V J f x) (ha : F.Adapted)
    (hx : x ∉ P) (hc : ∀ t ∉ P, coord (f t) = g t)
    {A : Vec d → Mat r} {B : Chart d r}
    (h : ∀ᶠ t in 𝓝 (g x), PresentedAt V.label J (fun y => V.H (f x) (pointAt (f x) y)) A B t)
    (hb : B.toFractions.Fixed σ) (hg : AnalyticAt ℂ g x) (hs : ∀ i, Linked σ (fun t => g (x+t) i) (fun t => g (x+t) i))
    (hk : ∀ i, Link σ (fun t => F.operationData J i (x+t)) (fun t => F.operationData J i (x+t))) :
    (F.C (f x) x * A (g x)).map σ = F.C (f x) x * A (g x) := by
  let L := F.C (f x) x
  let R := A (g x)
  let M := L * R
  let E := L⁻¹ * M.map σ * R⁻¹
  have hnc : x ∈ V.nativeChart P f (f x) := ⟨hx, V.covers _⟩
  have hL : L.det ≠ 0 := F.C_det hnc
  have hR : R.det ≠ 0 := h.self_of_nhds.det
  have hE : E.det ≠ 0 := mul_det (mul_det (inv_det hL) (det_map_equiv (σ := σ) (mul_det hL hR))) (inv_det hR)
  have huL := isUnit_iff_ne_zero.mpr hL
  have huR := isUnit_iff_ne_zero.mpr hR
  have hJ : MapsBracket J J E := by
    have hs' : σ ∘ g x = g x := funext fun i => by simpa using Linked.jet (hs i) 0
    have h₁ := (native_product F J hj hx).self_of_nhds
    have h₂ := maps_product h.self_of_nhds.bracket
    have h₃ : BracketMap (M.map σ) (product (B.J (g x))) (FilteredLine.bracket (F.operationData J) x) :=
      bracket_conjugate (chart_product hb hs') (bracket_link hk) (h₁.mul h₂)
    have hh : BracketMap E (product J) (product J) := ((h₁.inv hL).mul h₃).mul (h₂.inv hR)
    exact maps_of_product hh
  let F₀ := fun t => A (g t) * B.S (g t)
  have hnear : ∀ᶠ t in 𝓝 x, t ∈ V.nativeChart P f (f x) ∧
      (F₀ t).det ≠ 0 ∧ ∀ q, step V.label (F₀ t) q = step V.label (V.H (f x) (f t)) q := by
    filter_upwards [hg.continuousAt.eventually h,
      (V.nativeChart_open hf _).eventually_mem hnc] with t ht hn
    refine ⟨hn, mul_det ht.det ht.mem.2, fun q => ?_⟩
    have he : pointAt (f x) (g t) = f t := by rw [← hc t hn.1, pointAt_coord]
    exact (ht.flags q).trans (congrArg (fun y => step V.label (V.H (f x) y) q) he)
  let W := fun (T : Mat r) t => (F.C (f x) (x+t) * L⁻¹ * T) *
    (R⁻¹ * A (g (x+t)) * B.S (g (x+t)))
  have hw : Link σ (W M) (W (M.map σ)) :=
    Link.mul (Link.mul (native_link F hx (hk none)) (link_fixed rfl)) (frame_curve hg h hb hs)
  have hm : ∀ᶠ t in 𝓝 0, FilteredLine.upper V.label (W M t) := by
    filter_upwards [(FilteredLine.LineJet.translate x).eventually hnear] with t ht
    have he : W M t = F.C (f x) (x+t) * F₀ (x+t) := by
      simp only [W, M, mul_assoc, nonsing_inv_mul_cancel_left _ _ huL, mul_nonsing_inv_cancel_left _ _ huR, F₀]
    rw [he]
    exact (adapted_iff F ha ht.1 ht.2.1).mp ht.2.2
  have hp₀ : ∀ᶠ t in 𝓝 x, E ∈ parabolic V.label (V.H (f x) (f t)) := by
    apply FilteredLine.LineJet.untranslate
    filter_upwards [upper_link hw hm, (FilteredLine.LineJet.translate x).eventually hnear] with t ht hn
    have he : W (M.map σ) t = F.C (f x) (x+t) * (E * F₀ (x+t)) := by simp only [W, E, F₀, mul_assoc]
    rw [he] at ht
    have hg := (adapted_iff F ha hn.1 (mul_det hE hn.2.1)).mpr ht
    intro q v hv
    rw [← hg q, step_mul, hn.2.2 q]
    exact Set.mem_image_of_mem _ hv
  have he := hi E hE hJ hp₀
  have he' := congrArg (fun T : Mat r => L * T * R) he
  simpa only [E, mul_assoc, mul_nonsing_inv_cancel_left _ _ huL, nonsing_inv_mul _ huR, mul_one] using he'

/-- At each ordinary point the change from an arithmetic chart to
an adapted logarithmic frame lies in the field generated by that
point and one countable coefficient field independent of the point. -/
theorem exists_gauge_field (hj : J.Flat V) (ha : F.Adapted) (hc : ∀ t ∉ P, coord (f t) = g t)
    (hg : RationalCoordinates P g) {s : ℂ} (hs : s ∉ P) (hr : CurveRigidAt V J f s)
    (T : ZariskiPresentation (hp := hp) V J) :
    ∃ K : IntermediateField ℚ ℂ, Countable K ∧ ∀ (l : T.I) (x : ℂ), x ∉ P → g x ∈ (T.B l).domain →
      ∀ (σ : ℂ ≃+* ℂ), (∀ a ∈ K, σ a = a) → σ x = x →
        ((F.F x)⁻¹ * T.F l (f x)).map σ = (F.F x)⁻¹ * T.F l (f x) := by
  obtain ⟨K, hK, hL, hh⟩ := exists_link_field (regular_data F J hj) hg
  refine ⟨K, hK, fun l x hx hx' σ hσ he => ?_⟩
  let τ : ArithmeticAut := { toRingEquiv := σ, commutes' := fun a => hσ a.val (hL a.property) }
  have hm : coord (f x) ∈ (T.B l).domain := by rwa [hc x hx]
  have hz := T.realizes l (f x) hm
  rw [hc x hx] at hz
  obtain ⟨hl, hk⟩ := hh x hx σ hσ he
  have hi := CurveRigidAt.propagate hj hg hc hs hx hr
  have he := gauge_fixed F hj hi ha hx hc hz ((T.fixed_arithmetic τ).1 l) (hg.analytic hx) hl hk
  rwa [F.C_self, ← hc x hx, inMarking_center] at he

end
end ZilberPink.Coordinates.Descent

/-!
## A rational gauge on the punctured line

Pointwise invariance over a countable field gives a rational
germ. The identity principle continues the fraction over the
punctured line and supplies power bounds at all its ends.
-/

namespace ZilberPink.Coordinates.Descent
open AffinePrincipal Filter Fuchsian PlaneVariation FlagJets.Recenter PathCover
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {f : ℂ → ℂ} {F : ℂ → Mat r}

private theorem exists_ratio (K : IntermediateField ℚ ℂ) [Countable K]
    (ha : ∀ z ∉ P, AnalyticAt ℂ f z)
    (he : ∀ z ∉ P, ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → σ z = z → σ (f z) = f z) :
    ∃ p q : Polynomial ℂ, ∃ Q : Finset ℂ, ∀ t ∉ Q, f t = p.eval t / q.eval t := by
  letI := pathConnected_punctured P
  let x : punctured P := Classical.arbitrary _
  let a := lineCoord x.val
  have hproj : AnalyticAt ℂ (fun t : Vec 1 => t 0) a := analyticAt_pi_iff.mp analyticAt_id (0 : Fin 1)
  have hg : AnalyticAt ℂ (fun t : Vec 1 => f (t 0)) a :=
    (ha _ x.property).comp_of_eq hproj rfl
  have ht : ∀ᶠ t in 𝓝 a, t 0 ∉ P :=
    hproj.continuousAt.eventually (P.finite_toSet.isClosed.isOpen_compl.eventually_mem x.property)
  obtain ⟨u, v, hv, hu⟩ := regular_of_fixed K hg (ht.mono fun t ht σ hσ h =>
    he _ ht σ hσ (congrFun h 0))
  let pol := fun w : MvPolynomial (Fin 1) K => univariate (MvPolynomial.map (algebraMap K ℂ) w)
  have hp (w t) : (pol w).eval t = MvPolynomial.eval₂ (algebraMap K ℂ) (lineCoord t) w := by
    unfold pol
    rw [eval_univariate, MvPolynomial.eval_map]
  have hq : (pol v).eval x.val ≠ 0 := by rwa [hp]
  have hq' : pol v ≠ 0 := fun hh => hq (by rw [hh, Polynomial.eval_zero])
  have hd : (fun t => f t * (pol v).eval t) =ᶠ[𝓝 x.val] fun t => (pol u).eval t := by
    filter_upwards [(lineCoord_analytic _).continuousAt.eventually hu,
      (pol v).continuous.continuousAt.eventually_ne hq] with t ht hv
    apply (eq_div_iff hv).mp
    simpa only [hp] using ht
  have hpre : IsPreconnected (punctured P) := by
    rw [← Subtype.range_val (s := punctured P)]
    exact isPreconnected_range continuous_subtype_val
  have hp' (w : Polynomial ℂ) (t : ℂ) : AnalyticAt ℂ (fun z => w.eval z) t :=
    analyticAt_id.aeval_polynomial w
  have h := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
    (fun t ht => (ha t ht).fun_mul (hp' (pol v) t)) (fun t _ => hp' (pol u) t)
    hpre x.property hd
  refine ⟨pol u, pol v, P ∪ (pol v).roots.toFinset, fun t ht => ?_⟩
  obtain ⟨ht, hv⟩ := not_or.mp (Finset.mem_union.not.mp ht)
  rw [Multiset.mem_toFinset, Polynomial.mem_roots hq'] at hv
  exact (eq_div_iff hv).mpr (h ht)

theorem regular_matrix_of_ratios (ha : ∀ z ∉ P, AnalyticAt ℂ F z)
    (hh : ∀ i j, ∃ p q : Polynomial ℂ, ∃ Q : Finset ℂ, ∀ t ∉ Q, F t i j = p.eval t / q.eval t) :
    Fuchsian.Regular P F := by
  have hm {g : ℂ → ℂ} {a : ℂ} (hg : MeromorphicAt g a)
      (hn : ∀ Q : Finset ℂ, ∀ᶠ t in 𝓝[≠] a, g t ∉ Q) : MeromorphicAt (fun t => F (g t)) a := by
    have hp (p : Polynomial ℂ) : MeromorphicAt (fun t => p.eval (g t)) a := by
      simp_rw [Polynomial.eval_eq_sum_range]
      exact MeromorphicAt.fun_sum fun k _ => (MeromorphicAt.const _ _).mul (hg.pow k)
    apply meromorphic_entries
    intro i j
    obtain ⟨p, q, Q, h⟩ := hh i j
    exact ((hp p).div (hp q)).congr ((hn Q).mono fun t ht => (h _ ht).symm)
  exact regular_of_power_bounds ha
    (fun t _ => powerBoundAt_of_meromorphic (hm (MeromorphicAt.id t) (fun Q => eventually_off Q t)))
    (powerBoundInfinity_of_inv (powerBoundAt_of_meromorphic (hm (MeromorphicAt.id 0).inv eventually_off_inv)))

theorem regular_matrix_of_fixed (K : IntermediateField ℚ ℂ) [Countable K]
    (ha : ∀ z ∉ P, AnalyticAt ℂ F z)
    (he : ∀ z ∉ P, ∀ σ : ℂ ≃+* ℂ, (∀ a ∈ K, σ a = a) → σ z = z → (F z).map σ = F z) :
    Fuchsian.Regular P F := by
  exact regular_matrix_of_ratios ha fun i j => exists_ratio K (f := fun t => F t i j)
    (fun t ht => ((LogDegree.entry i j).analyticAt _).comp (ha t ht))
    (fun t ht σ hs he' => congrArg (fun M : Mat r => M i j) (he t ht σ hs he'))

end
end ZilberPink.Coordinates.Descent

/-!
## Logarithmic ends for visible filtered Lie connections along rational curves

The same adapted logarithmic realization on the original punctured
line works in every chart. In the convention for horizontal sections
the connection matrix is minus the coefficient of the chart.
-/

namespace ZilberPink.Coordinates.Descent
open Filter Matrix AffinePrincipal PlaneVariation Fuchsian FlagJets.Recenter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

section
variable {d r : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0} {V : Variation (obj p hp).M r} {J : Operation r}
    {P Q : Finset ℂ} {f : ℂ → part p} {g : ℂ → Vec d} {hf : Curve (model p) P f}

def ZariskiPresentation.logGauge (T : ZariskiPresentation (hp := hp) V J)
    (F : Global V hf) (i : T.I) (t : ℂ) : Mat r :=
  (F.F t)⁻¹ * T.F i (f t)


namespace ZariskiPresentation
variable (T : ZariskiPresentation (hp := hp) V J) (F : Global V hf) (i : T.I)
    (hc : ∀ t ∉ P, coord (f t) = g t) {t : ℂ} (ht : t ∉ P) (hm : g t ∈ (T.B i).domain)

include hc ht hm in
theorem logGauge_det : (T.logGauge F i t).det ≠ 0 :=
  mul_det (inv_det (F.basis t)) (T.frame_det (by rwa [hc t ht]))

include hc ht hm in
theorem logGauge_horizontal (hg : AnalyticAt ℂ g t) :
    HasDerivAt (T.logGauge F i)
      (F.connection t * T.logGauge F i t - T.logGauge F i t * (T.B i).pullEquation g t) t := by
  let x := f t
  let A := inMarking V (T.F i) x
  have hx : coord x = g t := hc t ht
  have h := (T.realizes i x (hx.symm ▸ hm)).self_of_nhds
  rw [hx] at h
  have hn : t ∈ V.nativeChart P f x := ⟨ht, V.covers _⟩
  have he : T.logGauge F i =ᶠ[𝓝 t] (fun s => F.C x s * A (g s)) := by
    filter_upwards [(V.nativeChart_open hf x).eventually_mem hn] with s hs
    have hu : pointAt x (g s) = f s := by rw [← hc s hs.1, pointAt_coord]
    unfold A inMarking
    rw [hu]
    change (F.F s)⁻¹ * T.F i (f s) = ((F.F s)⁻¹ * (V.patchMatrix x (f s))⁻¹) *
      (V.patchMatrix x (f s) * T.F i (f s))
    rw [mul_assoc, nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr (V.patchMatrix_det hs.2))]
  apply (((F.equation hn).fun_mul (presented_deriv h hg)).congr_of_eventuallyEq he).congr_deriv
  rw [he.self_of_nhds]
  simp only [mul_neg, sub_eq_add_neg, mul_assoc, A]

include hc ht hm in
theorem logGauge_filtered (ha : F.Adapted) (q : ℤ) :
    step V.label (T.logGauge F i t * (T.B i).S (g t)) q = step V.label 1 q := by
  let x := f t
  have hx : coord x = g t := hc t ht
  have h := (T.realizes i x (hx.symm ▸ hm)).self_of_nhds.flags q
  simp only [inMarking_center, pointAt_coord] at h
  rw [hx] at h
  rw [logGauge, mul_assoc, step_mul_congr _ h]
  exact ha t ht q

include hc ht hm in
theorem logGauge_bracket (hj : J.Flat V) :
    BracketMap (T.logGauge F i t) (product ((T.B i).J (g t))) (FilteredLine.bracket (F.operationData J) t) := by
  let x := f t
  have hx : coord x = g t := hc t ht
  have h := (T.realizes i x (hx.symm ▸ hm)).self_of_nhds.bracket
  rw [inMarking_center, hx] at h
  have hb := (native_product F J hj ht).self_of_nhds
  rw [F.C_self] at hb
  refine hb.mul (show BracketMap (T.F i x) (product ((T.B i).J (g t))) (product J) from ?_)
  intro v w
  unfold product
  rw [mulVec_mulVec, mulVec_mulVec, h]

include hc ht hm in
theorem logGauge_change (j : T.I) (hj : g t ∈ (T.B j).domain) :
    T.logGauge F i t * (T.E i j).A.matrix (g t) = T.logGauge F j t := by
  have hx := hc t ht
  unfold logGauge
  rw [mul_assoc, ← hx, T.change i j _ (hx.symm ▸ hm) (hx.symm ▸ hj)]

end ZariskiPresentation
/-- The actual comparison to any adapted global frame and its
inverse are rational over the complex numbers, with poles confined
to the complement of the chart on the base. -/
theorem ZariskiPresentation.regular_logGauge
    (T : ZariskiPresentation (hp := hp) V J) (hj : J.Flat V) (F : Global V hf) (ha : F.Adapted) (i : T.I)
    (hc : ∀ t ∉ P, coord (f t) = g t) (hrat : RationalCoordinates P g)
    {x : ℂ} (hx : x ∉ P) (hr : CurveRigidAt V J f x)
    (hP : ∀ t, t ∉ Q → t ∉ P ∧ g t ∈ (T.B i).domain) :
    Fuchsian.Regular Q (T.logGauge F i) ∧ Fuchsian.Regular Q (fun t => (T.logGauge F i t)⁻¹) := by
  obtain ⟨K, hK, h⟩ := exists_gauge_field F hj ha hc hrat hx hr T
  letI := hK
  let G := T.logGauge F i
  have hh : Horizontal Q ((T.B i).pullEquation g) F.connection G :=
    fun t ht => T.logGauge_horizontal F i hc (hP t ht).1 (hP t ht).2 (hrat.analytic (hP t ht).1)
  have hg (t) (ht : t ∉ Q) : (G t).det ≠ 0 := T.logGauge_det F i hc (hP t ht).1 (hP t ht).2
  have he (t) (ht : t ∉ Q) (σ : ℂ ≃+* ℂ) (hσ : ∀ a ∈ K, σ a = a) (hs : σ t = t) :
      (G t).map σ = G t := h i t (hP t ht).1 (hP t ht).2 σ hσ hs
  refine ⟨regular_matrix_of_fixed K hh.analytic he, regular_matrix_of_fixed K
    (fun t ht => Infinitesimal.analytic_inv_family (hh.analytic t ht) (hg t ht)) ?_⟩
  intro t ht σ hσ hs
  have hm := congrArg (fun M : Mat r => M.map σ)
    (mul_nonsing_inv (G t) (isUnit_iff_ne_zero.mpr (hg t ht)))
  change (G t * (G t)⁻¹).map σ = (1 : Mat r).map σ at hm
  rw [mul_map_equiv, he t ht σ hσ hs, show (1 : Mat r).map σ = 1 from map_one σ.toRingHom.mapMatrix] at hm
  exact (inv_eq_right_inv hm).symm

/-- A single rigid germ suffices for every chart on the whole rational curve. -/
theorem ZariskiPresentation.logarithmic_pull_on
    (T : ZariskiPresentation (hp := hp) V J) (hj : J.Flat V) (i : T.I)
    (hc : ∀ t ∉ P, coord (f t) = g t) (hg : RationalCoordinates P g)
    {x : ℂ} (hx : x ∉ P) (hr : CurveRigidAt V J f x)
    (h : ∀ t ∉ Q, t ∉ P ∧ g t ∈ (T.B i).domain) : LogarithmicEnds Q ((T.B i).pullEquation g) := by
  obtain ⟨F, ha⟩ := V.exists_adapted_global (hg.curve hc)
  have hl : LogarithmicEnds Q F.connection := by
    refine ⟨fun t _ => ?_, F.logarithmicEnds.infinite⟩
    by_cases ht : t ∈ P
    · exact F.logarithmicEnds.finite t ht
    exact LogFrameAt.of_analytic (F.analytic_connection ht)
  obtain ⟨h₁, h₂⟩ := T.regular_logGauge hj F ha i hc hg hx hr h
  exact hl.of_gauge h₂ h₁
    (fun t ht => mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (T.logGauge_det F i hc (h t ht).1 (h t ht).2)))
    (fun t ht => T.logGauge_horizontal F i hc (h t ht).1 (h t ht).2 (hg.analytic (h t ht).1))

theorem ZariskiPresentation.logarithmic_pull
    (T : ZariskiPresentation (hp := hp) V J) (hj : J.Flat V) (i : T.I)
    (hc : ∀ t ∉ P, coord (f t) = g t ∧ g t ∈ (T.B i).domain)
    (hg : RationalCoordinates P g) {x : ℂ} (hx : x ∉ P) (hr : CurveRigidAt V J f x) :
    LogarithmicEnds P ((T.B i).pullEquation g) :=
  T.logarithmic_pull_on hj i (fun t ht => (hc t ht).1) hg hx hr (fun t ht => ⟨ht, (hc t ht).2⟩)

end

variable {p : PrimeChart.Pol 1} {hp : p ≠ 0} {r : ℕ} {V : Variation (obj p hp).M r} {J : Operation r}

/-- The parametrization by the original affine coordinate. -/
def paramLine (p : PrimeChart.Pol 1) (hp : p ≠ 0) : ℂ → part p :=
  unpunctured p hp ∘ line (punctureSet p)

theorem paramLine_curve (p : PrimeChart.Pol 1) (hp : p ≠ 0) :
    Curve (model p) (punctureSet p) (paramLine p hp) :=
  fun t ht => (regular_unpunctured p hp).holomorphicCurveAt (line_curve _ t ht)

theorem coord_paramLine (p : PrimeChart.Pol 1) (hp : p ≠ 0) (t : ℂ) (ht : t ∉ punctureSet p) :
    coord (paramLine p hp t) = lineCoord t := by
  rw [← lineCoord_zero_index (coord (paramLine p hp t))]
  change lineCoord (value p (unpunctured p hp (line _ t))) = _
  rw [value_unpunctured, coord_line ht]

theorem Chart.finite_ends (B : Chart 1 r) (hn : B.domain.Nonempty) :
    ∃ P : Finset ℂ, ∀ t, t ∉ P ↔ t ∉ punctureSet p ∧ lineCoord t ∈ B.domain := by
  obtain ⟨q, hq⟩ := B.domain_principal
  let Q := MvPolynomial.map (algebraMap _ ℂ) q
  have he (u) : MvPolynomial.eval u Q = ev u q := MvPolynomial.eval_map _ _ _
  have hQ : Q ≠ 0 := by
    obtain ⟨z, hz⟩ := hn
    exact fun h => (hq z).mp hz (by rw [← he, h, map_zero])
  refine ⟨punctureSet p ∪ punctureSet Q, fun t => ?_⟩
  rw [Finset.mem_union, not_or, in_punctureSet Q hQ, he, hq]

def Chart.lineEquation (B : Chart 1 r) (t : ℂ) : Mat r := -B.K (lineCoord t) 0

theorem Chart.lineEquation_eq_pull (B : Chart 1 r) : B.lineEquation = B.pullEquation lineCoord := by
  funext t
  simp [Chart.pullEquation, Chart.lineEquation, lineCoord]

variable {w : (obj p hp).X} (D : V.MonodromySplit (obj p hp).smooth w)
local notation "U" => D.moving.variation
local notation "J" => D.E.adjointMap ℂ

theorem CurveRigidAt.paramLine (hi : D.flatIdeal = ⊥) {x : ℂ} (hx : x ∉ punctureSet p) :
    CurveRigidAt U J (Descent.paramLine p hp) x := by
  let f := Descent.paramLine p hp
  intro E hE hJ hF
  apply moving_flag_identity D (f x) hi hE
  · intro v u
    rw [← D.E.adjoint_mulVec, ← D.E.adjoint_mulVec, mulVec_mulVec, mulVec_mulVec, hJ]
  have h : ∀ᶠ t in 𝓝 x, E ∈ parabolic (U).label ((U).H (f x) (pointAt (f x) (lineCoord t))) := by
    filter_upwards [hF, (punctureSet p).finite_toSet.isClosed.isOpen_compl.eventually_mem hx] with t ht hn
    rwa [← coord_paramLine p hp t hn, pointAt_coord]
  change ∀ᶠ z in 𝓝 (coord (f x)), E ∈ parabolic (U).label ((U).H (f x) (pointAt (f x) z))
  rw [show coord (f x) = _ from coord_paramLine p hp x hx]
  have hproj : Tendsto (fun z : Vec 1 => z 0) (𝓝 (lineCoord x)) (𝓝 x) :=
    (continuous_apply 0).tendsto (lineCoord x)
  simpa only [lineCoord_zero_index] using hproj.eventually h

/-- Every nonempty chart has logarithmic ends at all points omitted
from the chart or base and at infinity. The base equation may have
arbitrary complex coefficients. -/
theorem ZariskiPresentation.logarithmic_chart (T : ZariskiPresentation (hp := hp) U J)
    (hi : D.flatIdeal = ⊥) (i : T.I) (hn : (T.B i).domain.Nonempty) :
    ∃ P : Finset ℂ, (∀ t, t ∉ P ↔ t ∉ punctureSet p ∧ lineCoord t ∈ (T.B i).domain) ∧
      LogarithmicEnds P (T.B i).lineEquation := by
  obtain ⟨P, hP⟩ := (T.B i).finite_ends (p := p) hn
  have h : RationalCoordinates (punctureSet p) lineCoord :=
    fun _ => ⟨Polynomial.X, 1, fun t _ => by simp [lineCoord]⟩
  let x := AffineLine.coord (line (punctureSet p) 0)
  have hx : x ∉ punctureSet p := AffineLine.coord_notMem _
  rw [(T.B i).lineEquation_eq_pull]
  exact ⟨P, hP, T.logarithmic_pull_on D.flat_bracket i (coord_paramLine p hp) h hx
    (CurveRigidAt.paramLine D hi hx) (fun t => (hP t).mp)⟩

end
end ZilberPink.Coordinates.Descent
