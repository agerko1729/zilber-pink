import ZilberPink.FilteredLie.Charts
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import ZilberPink.Recenter.Ramification

/-!
# Finite Zariski presentations, integrability and semilinear comparison
-/

/-!
## A finite Zariski presentation of the filtered Lie connection

Chart domains are arithmetic principal opens restricted to the
original base. The rational matrices preserve flags and brackets
and obey the horizontal equation, the identity and the cocycle
law at every point of the intersections. The comparison with the
lattice system is analytic in each flat marking.
-/

namespace ZilberPink.Coordinates.Descent
open Filter Matrix AffinePrincipal PlaneVariation FlagJets.Recenter
open scoped Topology
noncomputable section
variable {d r : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}

/-- Pointwise frames use the native marking at each point. To
differentiate them, first transport to the marking at x. -/
def inMarking (V : Variation (model p) r) (F : part p → Mat r)
    (x : part p) (t : Vec d) : Mat r :=
  let y := pointAt x t
  mark V x y y * F y

/-- Finite rational gluing data and an analytic realization in the
given variation. The bracket is specified in the flat markings. -/
structure ZariskiPresentation (V : Variation (obj p hp).M r) (J : Operation r) where
  I : Finset (part p)
  B : I → Chart d r
  cover : ∀ x : part p, ∃ i, coord x ∈ (B i).domain
  E : ∀ i j, Transition V.label (B i) (B j)
  identity : ∀ i z, z ∈ (B i).domain → (E i i).A.matrix z = 1
  cocycle : ∀ i j k z, z ∈ (B i).domain → z ∈ (B j).domain → z ∈ (B k).domain →
    (E i j).A.matrix z * (E j k).A.matrix z = (E i k).A.matrix z
  F : I → part p → Mat r
  change : ∀ i j x, coord x ∈ (B i).domain → coord x ∈ (B j).domain →
    F i x * (E i j).A.matrix (coord x) = F j x
  realizes : ∀ i x, coord x ∈ (B i).domain → ∀ᶠ z in 𝓝 (coord x),
    PresentedAt V.label J (fun z => V.H x (pointAt x z)) (inMarking V (F i) x) (B i) z

end
end ZilberPink.Coordinates.Descent

/-!
## Integrability of the rational connection

The horizontal frame satisfies ∂ᵢA = A Kᵢ. Commuting two
derivatives and cancelling the frame gives zero curvature.
-/

namespace ZilberPink.Coordinates.Descent
open AffinePrincipal Filter Matrix PlaneVariation
open scoped Topology
noncomputable section

variable {d r : ℕ} {z : Vec d} {A H : Vec d → Mat r} {α : Fin r → ℤ}
    {J : Operation r} {B : Chart d r}

/-- Curvature in the two coordinate directions. -/
def Chart.curvature (B : Chart d r) (z : Vec d) (i j : Fin d) : Mat r :=
  derivativeAt (fun t => B.K t j) z (Pi.single i 1) -
    derivativeAt (fun t => B.K t i) z (Pi.single j 1) +
    (B.K z i * B.K z j - B.K z j * B.K z i)

private theorem mixed (h : ∀ a b, AnalyticAt ℂ (fun t => A t a b) z) (u v : Vec d) :
    derivativeAt (fun t => derivativeAt A t v) z u =
      derivativeAt (fun t => derivativeAt A t u) z v := by
  ext a b
  let f := fun t => A t a b
  have hd := (h a b).fderiv.differentiableAt.hasFDerivAt
  have he (u v : Vec d) : fderiv ℂ (fun t => fderiv ℂ f t v) z u = fderiv ℂ (fderiv ℂ f) z u v :=
    DFunLike.congr_fun ((ContinuousLinearMap.apply ℂ ℂ v).hasFDerivAt.comp z hd).fderiv u
  change fderiv ℂ (fun t => fderiv ℂ f t v) z u = fderiv ℂ (fun t => fderiv ℂ f t u) z v
  rw [he, he]
  exact second_derivative_symmetric_of_eventually
    ((h a b).eventually_analyticAt.mono fun _ h => h.differentiableAt.hasFDerivAt) hd u v

theorem curvature_of_presented (h : ∀ᶠ t in 𝓝 z, PresentedAt α J H A B t) (i j : Fin d) :
    B.curvature z i j = 0 := by
  let e := fun i : Fin d => (Pi.single i 1 : Vec d)
  have hz := h.self_of_nhds
  have hd (i j : Fin d) : derivativeAt (fun t => derivativeAt A t (e j)) z (e i) =
      A z * (derivativeAt (fun t => B.K t j) z (e i) + B.K z i * B.K z j) := by
    have he : (fun t => derivativeAt A t (e j)) =ᶠ[𝓝 z] (fun t => A t * B.K t j) :=
      h.mono fun _ ht => ht.ode j
    have hk (a b) : DifferentiableAt ℂ (fun t => B.K t j a b) z :=
      (B.analyticAt hz.mem.1 (.inr (.inl j), a, b)).differentiableAt
    rw [derivativeAt_congr he, derivativeAt_mul (fun a b => (hz.analytic a b).differentiableAt) hk,
      show derivativeAt A z (e i) = _ from hz.ode i, mul_add, mul_assoc]
  have he := (hd i j).symm.trans ((mixed hz.analytic (e i) (e j)).trans (hd j i))
  have hc := congrArg (fun M : Mat r => (A z)⁻¹ * M) he
  simp only [nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hz.det)] at hc
  unfold Chart.curvature
  rw [sub_add_sub_comm]
  exact sub_eq_zero.mpr hc

variable {p : PrimeChart.Pol d} {hp : p ≠ 0} {V : Variation (obj p hp).M r}

theorem ZariskiPresentation.curvature_eq_zero (T : ZariskiPresentation (hp := hp) V J)
    (l : T.I) (x : part p) (hx : coord x ∈ (T.B l).domain) (i j : Fin d) :
    (T.B l).curvature (coord x) i j = 0 :=
  curvature_of_presented (T.realizes l x hx) i j

end
end ZilberPink.Coordinates.Descent

/-!
## Coefficient fields of finite Zariski presentations

Only finitely many algebraic numbers occur in the rational formulas
for the charts and their changes of frame.
-/

namespace ZilberPink.Coordinates.Descent
open AffinePrincipal PlaneVariation
noncomputable section

variable {d r : ℕ} {I : Type} {σ τ : ℂ ≃+* ℂ} {a b : Vec d} {q : Poly d}

/-- Pointwise invariance of the coefficients. -/
def Fixes (σ : ℂ ≃+* ℂ) (q : Poly d) : Prop :=
  ∀ m, σ (q.coeff m).val = (q.coeff m).val

theorem Fixes.eval (h : Fixes σ q) (he : σ ∘ a = b) : σ (ev a q) = ev b q := by
  let Q := MvPolynomial.map (algebraMap _ ℂ) q
  have hf : MvPolynomial.map σ.toRingHom Q = Q := by
    ext m
    simp only [Q, MvPolynomial.coeff_map]
    exact h m
  have hv (t) : MvPolynomial.eval t Q = ev t q := MvPolynomial.eval_map _ _ _
  have ht := MvPolynomial.map_eval σ.toRingHom a Q
  change σ (MvPolynomial.eval a Q) = MvPolynomial.eval (σ ∘ a) _ at ht
  rwa [hf, he, hv, hv] at ht

def Fractions.Fixed (F : Fractions d I) (σ : ℂ ≃+* ℂ) : Prop :=
  Fixes σ F.den ∧ ∀ i, Fixes σ (F.num i)

theorem Fractions.Fixed.eval {F : Fractions d I} (h : F.Fixed σ) (he : σ ∘ a = b) (i : I) :
    σ (F.eval a i) = F.eval b i := by
  rw [Fractions.eval, map_div₀, (h.2 i).eval he, h.1.eval he]
  rfl

variable {p : PrimeChart.Pol d} {hp : p ≠ 0} {V : Variation (obj p hp).M r} {J : Operation r}

namespace ZariskiPresentation
variable (T : ZariskiPresentation (hp := hp) V J)

/-- Automorphisms fixing the formulas, including the gluing matrices. -/
def Fixed (σ : ℂ ≃+* ℂ) : Prop :=
  (∀ i, (T.B i).toFractions.Fixed σ) ∧ ∀ i j, (T.E i j).A.Fixed σ

private theorem fixed_of_all (h : ∀ q : Poly d, Fixes σ q) : T.Fixed σ :=
  ⟨fun _ => ⟨h _, fun _ => h _⟩, fun _ _ => ⟨h _, fun _ => h _⟩⟩

theorem fixed_arithmetic (σ : ArithmeticAut) : T.Fixed σ.toRingEquiv :=
  T.fixed_of_all fun q m => σ.commutes (q.coeff m)

theorem fixed_one : T.Fixed 1 := T.fixed_of_all fun _ _ => rfl

theorem fixed_mul (hτ : T.Fixed τ) (hσ : T.Fixed σ) : T.Fixed (τ * σ) := by
  have h {q : Poly d} (hτ : Fixes τ q) (hσ : Fixes σ q) : Fixes (τ * σ) q :=
    fun m => (congrArg τ (hσ m)).trans (hτ m)
  have hf {I : Type} {F : Fractions d I} (hτ : F.Fixed τ) (hσ : F.Fixed σ) : F.Fixed (τ * σ) :=
    ⟨h hτ.1 hσ.1, fun i => h (hτ.2 i) (hσ.2 i)⟩
  exact ⟨fun i => hf (hτ.1 i) (hσ.1 i), fun i j => hf (hτ.2 i j) (hσ.2 i j)⟩

/-- The common coefficient field may be enlarged to contain any
specified finite list of algebraic numbers. -/
theorem exists_field_with (S : Finset ℂ) (hs : ∀ c ∈ S, IsAlgebraic ℚ c) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ (∀ c ∈ S, c ∈ K) ∧
      ∀ σ : ℂ ≃+* ℂ, (∀ c : ℂ, c ∈ K → σ c = c) → T.Fixed σ := by
  classical
  let U := T.I × (Option (Slots d r) ⊕ T.I × Option (Fin r × Fin r))
  let f : U → Poly d := fun ⟨i, k⟩ =>
    match k with
    | .inl none => (T.B i).den
    | .inl (some t) => (T.B i).num t
    | .inr (j, none) => (T.E i j).A.den
    | .inr (j, some t) => (T.E i j).A.num t
  let C := Finset.univ.biUnion fun i : U => (f i).support.image fun m => ((f i).coeff m).val
  let K := IntermediateField.adjoin ℚ (↑(S ∪ C) : Set ℂ)
  have hK : FiniteDimensional ℚ K := by
    apply IntermediateField.finiteDimensional_adjoin
    intro c hc
    rcases Finset.mem_union.mp hc with h | h
    · exact (hs c h).isIntegral
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hi
    exact (mem_algebraicClosure_iff.mp ((f i).coeff m).property).isIntegral
  refine ⟨K, hK, fun c h => IntermediateField.subset_adjoin ℚ _ (Finset.mem_union_left C h), ?_⟩
  intro σ hσ
  have h (i : U) : Fixes σ (f i) := by
    intro m
    apply hσ
    by_cases hm : m ∈ (f i).support
    · apply IntermediateField.subset_adjoin
      exact Finset.mem_union_right S (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_univ _, Finset.mem_image_of_mem _ hm⟩)
    rw [MvPolynomial.notMem_support_iff.mp hm]
    exact K.zero_mem
  exact ⟨fun i => ⟨h (i, .inl none), fun t => h (i, .inl (some t))⟩,
    fun i j => ⟨h (i, .inr (j, none)), fun t => h (i, .inr (j, some t))⟩⟩

theorem exists_field :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
      ∀ σ : ℂ ≃+* ℂ, (∀ c : ℂ, c ∈ K → σ c = c) → T.Fixed σ := by
  obtain ⟨K, hK, _, h⟩ := T.exists_field_with ∅ (by simp)
  exact ⟨K, hK, h⟩

/-- For an algebraic principal equation the same field can also be
chosen to make evaluation of the base equation equivariant. -/
theorem exists_field_base (ha : PrimeChart.ArithmeticProjection.Algebraic p) :
    ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧
      ∀ σ : ℂ ≃+* ℂ, (∀ c : ℂ, c ∈ K → σ c = c) → T.Fixed σ ∧
        ∀ a, σ (MvPolynomial.eval a p) = MvPolynomial.eval (σ ∘ a) p := by
  classical
  let S := p.support.image p.coeff
  have hs : ∀ c ∈ S, IsAlgebraic ℚ c := by
    intro c hc
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hc
    exact ha m
  obtain ⟨K, hK, hS, h⟩ := T.exists_field_with S hs
  refine ⟨K, hK, fun σ hσ => ⟨h σ hσ, fun a => ?_⟩⟩
  have hf : MvPolynomial.map σ.toRingHom p = p := by
    ext m
    rw [MvPolynomial.coeff_map]
    by_cases hm : m ∈ p.support
    · exact hσ _ (hS _ (Finset.mem_image_of_mem _ hm))
    rw [MvPolynomial.notMem_support_iff.mp hm, map_zero]
  have he := MvPolynomial.map_eval σ.toRingHom a p
  rw [hf] at he
  exact he

end ZariskiPresentation

end
end ZilberPink.Coordinates.Descent

/-!
## Semilinear comparisons on the fibers of a presentation

The arithmetic chart changes make the comparison independent
of chart. It composes whenever the indicated points belong to
the base, even if that base is not defined over the algebraic
numbers. There is no rationality assertion on the Betti matrices.
-/

namespace ZilberPink.Coordinates.Descent

open Matrix Filter Set AffinePrincipal PlaneVariation FlagJets.Recenter
noncomputable section

variable {d r : ℕ} {a b : Vec d} {σ τ : ℂ ≃+* ℂ}

theorem mul_map_equiv (σ : ℂ ≃+* ℂ) (A B : Mat r) : (A * B).map σ = A.map σ * B.map σ :=
  map_mul σ.toRingHom.mapMatrix A B

theorem det_map_equiv {A : Mat r} (h : A.det ≠ 0) : (A.map σ).det ≠ 0 := by
  change (σ.toRingHom.mapMatrix A).det ≠ 0
  rw [← RingHom.map_det]
  exact (map_ne_zero σ).mpr h

theorem step_map_equiv (σ : ℂ ≃+* ℂ) (a : Fin r → ℤ) (B : Mat r) (q : ℤ) :
    step a (B.map σ) q = (fun v : Vec r => σ ∘ v) '' step a B q := by
  have he (u : Vec r) : (B.map σ).mulVec (σ ∘ u) = σ ∘ B.mulVec u :=
    funext fun i => (σ.toRingHom.map_mulVec B u i).symm
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    let w := σ.symm ∘ u
    have hw : σ ∘ w = u := funext fun i => σ.apply_symm_apply _
    refine ⟨B.mulVec w, ⟨w, fun i h => ?_, rfl⟩, ?_⟩
    · simp [w, hu i h]
    change σ ∘ B.mulVec w = _
    rw [←he, hw]
  rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
  exact ⟨σ ∘ u, fun i h => by simp [hu i h], he u⟩

theorem Chart.S_conjugate (C : Chart d r) (hc : C.toFractions.Fixed σ) (h : σ ∘ a = b) : (C.S a).map σ = C.S b :=
  Matrix.ext fun i j => hc.eval h (.inl (), i, j)

theorem Chart.mem_conjugate (C : Chart d r) (hc : C.toFractions.Fixed σ) (h : σ ∘ a = b) (ha : a ∈ C.domain) :
    b ∈ C.domain := by
  constructor
  · rw [←hc.1.eval h]
    exact (map_ne_zero σ).mpr ha.1
  rw [←C.S_conjugate hc h]
  exact det_map_equiv (σ := σ) ha.2

theorem Chart.J_conjugate (C : Chart d r) (hc : C.toFractions.Fixed σ) (h : σ ∘ a = b) (v : Vec r) :
    (C.J a v).map σ = C.J b (σ ∘ v) := by
  ext i j
  change σ ((∑ k, v k • C.Jcol a k) i j) = (∑ k, σ (v k) • C.Jcol b k) i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, map_sum, map_mul, Jcol, hc.eval h]

variable {p : PrimeChart.Pol d} {hp : p ≠ 0}

theorem inMarking_center (V : Variation (model p) r) (F : part p → Mat r) (x : part p) :
    inMarking V F x (coord x) = F x := by
  rw [inMarking, pointAt_coord,
    show mark V x x x = 1 from congrArg RationalChange.l (V.transition_self (V.covers x)), one_mul]

namespace ZariskiPresentation

variable {V : Variation (obj p hp).M r} {J : Operation r} (T : ZariskiPresentation (hp := hp) V J)
    {x y z : part p} {i : T.I}

theorem frame_det (hx : coord x ∈ (T.B i).domain) : (T.F i x).det ≠ 0 := by
  simpa only [inMarking_center] using (T.realizes i x hx).self_of_nhds.det

/-- The matrix part of a semilinear fiber comparison. Its meaning
is restricted to pairs with conjugate affine coordinates. -/
def transport (x y : part p) (σ : ℂ ≃+* ℂ) : Mat r :=
  let i := Classical.choose (T.cover x)
  T.F i y * ((T.F i x).map σ)⁻¹

theorem transport_mul (hs : T.Fixed σ) (he : σ ∘ coord x = coord y) (hx : coord x ∈ (T.B i).domain) :
    T.transport x y σ * (T.F i x).map σ = T.F i y := by
  let j := Classical.choose (T.cover x)
  have hj : coord x ∈ (T.B j).domain := Classical.choose_spec (T.cover x)
  have hE : ((T.E j i).A.matrix (coord x)).map σ = (T.E j i).A.matrix (coord y) :=
    Matrix.ext fun k l => (hs.2 j i).eval he (k, l)
  change T.F j y * ((T.F j x).map σ)⁻¹ * (T.F i x).map σ = _
  rw [← T.change j i x hj hx, mul_map_equiv, mul_assoc,
    nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr (det_map_equiv (σ := σ) (T.frame_det hj))), hE]
  exact T.change j i y ((T.B j).mem_conjugate (hs.1 j) he hj) ((T.B i).mem_conjugate (hs.1 i) he hx)

/-- The formula holds on any chart containing the source. -/
theorem transport_eq (hs : T.Fixed σ) (he : σ ∘ coord x = coord y) (hx : coord x ∈ (T.B i).domain) :
    T.transport x y σ = T.F i y * ((T.F i x).map σ)⁻¹ := by
  rw [← T.transport_mul hs he hx, mul_assoc, mul_nonsing_inv _
    (isUnit_iff_ne_zero.mpr (det_map_equiv (σ := σ) (T.frame_det hx))), mul_one]

theorem transport_det (hs : T.Fixed σ) (he : σ ∘ coord x = coord y) : (T.transport x y σ).det ≠ 0 := by
  obtain ⟨i, hi⟩ := T.cover x
  rw [T.transport_eq hs he hi]
  exact mul_det (T.frame_det ((T.B i).mem_conjugate (hs.1 i) he hi)) (inv_det (det_map_equiv (σ := σ) (T.frame_det hi)))

@[simp] theorem transport_one (x : part p) : T.transport x x 1 = 1 := by
  obtain ⟨i, hi⟩ := T.cover x
  rw [T.transport_eq (σ := 1) (x := x) (y := x) T.fixed_one rfl hi]
  exact mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (T.frame_det hi))

/-- Composition applies the second automorphism to the first matrix. -/
theorem transport_cocycle (hs : T.Fixed σ) (ht : T.Fixed τ) (he : σ ∘ coord x = coord y) (hf : τ ∘ coord y = coord z) :
    T.transport x z (τ * σ) = T.transport y z τ * (T.transport x y σ).map τ := by
  obtain ⟨i, hi⟩ := T.cover x
  have hg : (τ * σ) ∘ coord x = coord z := by
    change τ ∘ (σ ∘ coord x) = _
    rw [he, hf]
  have hn := det_map_equiv (σ := τ * σ) (T.frame_det hi)
  apply ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hn)).mul_right_cancel
  rw [T.transport_mul (T.fixed_mul ht hs) hg hi, mul_assoc,
    show (T.F i x).map (τ * σ) = ((T.F i x).map σ).map τ from rfl, ←mul_map_equiv,
    T.transport_mul hs he hi, T.transport_mul ht hf ((T.B i).mem_conjugate (hs.1 i) he hi)]

theorem transport_flags (hs : T.Fixed σ) (he : σ ∘ coord x = coord y) (q : ℤ) :
    step V.label (T.transport x y σ * (V.H x x).map σ) q = step V.label (V.H y y) q := by
  obtain ⟨i, hi⟩ := T.cover x
  have h (t : part p) (ht : coord t ∈ (T.B i).domain) :
      step V.label (T.F i t * (T.B i).S (coord t)) q = step V.label (V.H t t) q := by
    simpa only [inMarking_center, pointAt_coord] using (T.realizes i t ht).self_of_nhds.flags q
  rw [step_mul, step_map_equiv, ← h x hi, ← step_map_equiv, ← step_mul, mul_map_equiv, ←mul_assoc,
    T.transport_mul hs he hi, (T.B i).S_conjugate (hs.1 i) he, h y ((T.B i).mem_conjugate (hs.1 i) he hi)]

private theorem map_vec (σ : ℂ ≃+* ℂ) (F : Mat r) (v : Vec r) :
    σ ∘ F.mulVec v = (F.map σ).mulVec (σ ∘ v) :=
  funext fun i => σ.toRingHom.map_mulVec F v i

theorem transport_intertwines (hs : T.Fixed σ) (he : σ ∘ coord x = coord y) :
    ∀ u v, (T.transport x y σ).mulVec (σ ∘ (J u).mulVec v) =
      (J ((T.transport x y σ).mulVec (σ ∘ u))).mulVec ((T.transport x y σ).mulVec (σ ∘ v)) := by
  obtain ⟨i, hi⟩ := T.cover x
  have hy := (T.B i).mem_conjugate (hs.1 i) he hi
  have h (t : part p) (ht : coord t ∈ (T.B i).domain) (a b : Vec r) :
      (J ((T.F i t).mulVec a)).mulVec ((T.F i t).mulVec b) =
        (T.F i t).mulVec (((T.B i).J (coord t) a).mulVec b) := by
    have hj := (T.realizes i t ht).self_of_nhds.bracket a
    rw [inMarking_center] at hj
    rw [mulVec_mulVec, mulVec_mulVec, hj]
  have hm (a : Vec r) : (T.transport x y σ).mulVec (σ ∘ (T.F i x).mulVec a) =
      (T.F i y).mulVec (σ ∘ a) := by
    rw [map_vec, mulVec_mulVec, T.transport_mul hs he hi]
  have hu : Function.Surjective (T.F i x).mulVec := by
    intro v
    refine ⟨(T.F i x)⁻¹.mulVec v, ?_⟩
    rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (T.frame_det hi)), one_mulVec]
  intro v w
  obtain ⟨a, rfl⟩ := hu v
  obtain ⟨b, rfl⟩ := hu w
  rw [h x hi, hm, hm, hm, h y hy, map_vec, (T.B i).J_conjugate (hs.1 i) he]

end ZariskiPresentation
end
end ZilberPink.Coordinates.Descent

/-!
## Taylor comparison in one rational chart

On conjugate affine rays the connection gives conjugate
recurrences for the derivatives in the two flat markings. Lower
triangular coordinates are rational in the flag frame near the
identity. No convergence assertion is conjugated.
-/

namespace ZilberPink.Coordinates.Descent

open Filter Matrix AffinePrincipal PlaneVariation FlagJets FlagJets.Recenter FrameConjugate
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {d r n : ℕ} {σ : ℂ ≃+* ℂ}
    {f g : ℂ → ℂ} {A B F G : ℂ → Mat r}

private def Linked (σ : ℂ ≃+* ℂ) (f g : ℂ → ℂ) := ∀ n, Related σ n f g
private def Link (σ : ℂ ≃+* ℂ) (A B : ℂ → Mat r) :=
  ∀ i j, Linked σ (fun t => A t i j) (fun t => B t i j)

private theorem Linked.jet (h : Linked σ f g) (k : ℕ) : σ (iteratedDeriv k f 0) = iteratedDeriv k g 0 :=
  ((related_iff.mp (h (k+1))).2.2 k (by omega)).symm

private theorem Linked.congr {u v : ℂ → ℂ} (h : Linked σ f g) (hu : f =ᶠ[𝓝 0] u) (hv : g =ᶠ[𝓝 0] v) :
    Linked σ u v := fun n => (h n).congr hu hv

private theorem Linked.div {u v : ℂ → ℂ} (h : Linked σ f g) (k : Linked σ u v) (hu : u 0 ≠ 0) :
    Linked σ (fun t => f t / u t) (fun t => g t / v t) := by
  intro n
  simpa only [div_eq_mul_inv] using (h n).mul (FrameConjugate.inverse k hu n)

private theorem linked_eval {I K : Type} [CommRing K] {u v : ℂ → I → ℂ}
    (h : ∀ i, Linked σ (fun t => u t i) (fun t => v t i)) (f : K →+* ℂ)
    (p : MvPolynomial I K) (hf : ∀ m, σ (f (p.coeff m)) = f (p.coeff m)) :
    Linked σ (fun t => MvPolynomial.eval₂ f (u t) p) (fun t => MvPolynomial.eval₂ f (v t) p) := by
  intro n
  let g := σ.toRingHom.comp f
  have he t : MvPolynomial.eval₂ g (v t) p = MvPolynomial.eval₂ f (v t) p := by
    have hz m : g (p.coeff m) = f (p.coeff m) := hf m
    simp only [MvPolynomial.eval₂_eq, hz]
  simp_rw [← he]
  clear he hf
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [MvPolynomial.eval₂_C]
    exact Related.const (f c)
  | add p q hp hq => simpa only [MvPolynomial.eval₂_add] using hp.add hq
  | mul_X p i hp => simpa only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X] using hp.mul (h i n)

private theorem related_sum {u v : Fin r → ℂ → ℂ}
    (h : ∀ i, Related σ n (u i) (v i)) (s : Finset (Fin r)) :
    Related σ n (fun t => ∑ i ∈ s, u i t) (fun t => ∑ i ∈ s, v i t) := by
  induction s using Finset.induction_on with
  | empty => simpa using Related.const (σ := σ) (n := n) 0
  | insert a s ha ih => simpa only [Finset.sum_insert ha] using (h a).add ih

private theorem Link.mul (h : Link σ A B) (k : Link σ F G) :
    Link σ (fun t => A t * F t) (fun t => B t * G t) :=
  fun i j n => related_sum (fun l => (h i l n).mul (k l j n)) Finset.univ

private theorem Link.inv (h : Link σ A B) (hd : (A 0).det ≠ 0) :
    Link σ (fun t => (A t)⁻¹) (fun t => (B t)⁻¹) := by
  let X := Matrix.mvPolynomialX (Fin r) (Fin r) ℤ
  let e := fun (T : Mat r) => MvPolynomial.eval₂Hom (Int.castRingHom ℂ) (fun i : Fin r × Fin r => T i.1 i.2)
  have he T : (e T).mapMatrix X = T := Matrix.mvPolynomialX_map_eval₂ _ _
  have hdet T : e T X.det = T.det := by rw [RingHom.map_det, he]
  have hadj T i j : e T (X.adjugate i j) = T.adjugate i j :=
    congrArg (fun U : Mat r => U i j) (((e T).map_adjugate X).trans (congrArg Matrix.adjugate (he T)))
  have ht p : Linked σ (fun t => e (A t) p) (fun t => e (B t) p) :=
    linked_eval (fun ij : Fin r × Fin r => h ij.1 ij.2) _ p (fun m => map_intCast σ (p.coeff m))
  have H : Linked σ (fun t => (A t).det) (fun t => (B t).det) := by simpa only [hdet] using ht X.det
  intro i j n
  simpa only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul, hadj]
    using (FrameConjugate.inverse H hd n).mul (ht (X.adjugate i j) n)

private theorem Link.solution (h : Link σ A B)
    (hf : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0) (hg : ∀ i j, AnalyticAt ℂ (fun t => G t i j) 0)
    (hf' : Adjacent.Solves A F) (hg' : Adjacent.Solves B G) (h₀ : (F 0).map σ = G 0) : Link σ F G := by
  have he (n : ℕ) : ∀ i j, Related σ n (fun t => F t i j) (fun t => G t i j) := by
    induction n with
    | zero => exact fun i j => ⟨hf i j, hg i j, fun _ hk => (Nat.not_lt_zero _ hk).elim⟩
    | succ n ih =>
      intro i j
      refine related_iff.mpr ⟨hf i j, hg i j, fun k hk => ?_⟩
      cases k with
      | zero => simpa using congrArg (fun T : Mat r => T i j) h₀.symm
      | succ k =>
        rw [iteratedDeriv_succ', iteratedDeriv_succ', (hf' i j).iteratedDeriv_eq, (hg' i j).iteratedDeriv_eq]
        exact (related_iff.mp (related_sum (fun l => (h i l n).mul (ih l j)) Finset.univ)).2.2 k (by omega)
  exact fun i j n => he n i j

private def ray (b v : Vec d) (t : ℂ) := b + t • v

@[simp] private theorem ray_zero (b v : Vec d) : ray b v 0 = b := by simp [ray]

private theorem ray_analytic (b v : Vec d) : AnalyticAt ℂ (ray b v) 0 :=
  analyticAt_const.add (analyticAt_id.smul analyticAt_const)

private theorem ray_near (b v : Vec d) : Tendsto (ray b v) (𝓝 0) (𝓝 b) := by
  simpa only [ray_zero] using (ray_analytic b v).continuousAt.tendsto

private theorem fraction_link {I : Type} (D : Fractions d I) {b c : Vec d}
    (hf : D.Fixed σ) (he : σ ∘ b = c) (hb : ev b D.den ≠ 0) (v : Vec d) (i : I) :
    Linked σ (fun t => D.eval (ray b v t) i) (fun t => D.eval (ray c (σ ∘ v) t) i) := by
  have hl (i) : Linked σ (fun t => ray b v t i) (fun t => ray c (σ ∘ v) t i) := by
    rw [← he]
    exact fun _ => (Related.const (b i)).add (Related.id.mul (Related.const (v i)))
  exact (linked_eval hl (algebraMap _ ℂ) (D.num i) (hf.2 i)).div
    (linked_eval hl (algebraMap _ ℂ) D.den hf.1) (by rw [ray_zero]; exact hb)

private def atRay (A : Vec d → Mat r) (E : Mat r) (b v : Vec d) (t : ℂ) :=
  E * A (ray b v t)

private def onRay (B : Chart d r) (b v : Vec d) (t : ℂ) :=
  ∑ k, v k • B.K (ray b v t) k

private theorem solves_ray {a : Fin r → ℤ} {J : Operation r} {H A : Vec d → Mat r} {B : Chart d r}
    {b : Vec d} (h : ∀ᶠ t in 𝓝 b, PresentedAt a J H A B t) (E : Mat r) (v : Vec d) :
    (∀ i j, AnalyticAt ℂ (fun t => atRay A E b v t i j) 0) ∧
      Adjacent.Solves (fun t => (onRay B b v t)ᵀ) (fun t => (atRay A E b v t)ᵀ) := by
  have ha i j : AnalyticAt ℂ (fun t => atRay A E b v t i j) 0 :=
    Finset.analyticAt_fun_sum Finset.univ fun l _ => (analyticAt_const (v := E i l)).mul
      ((h.self_of_nhds.analytic l j).comp_of_eq (ray_analytic b v) (ray_zero b v))
  refine ⟨ha, fun i j => ?_⟩
  filter_upwards [(ray_near b v).eventually h] with t ht
  have hd : HasDerivAt (ray b v) v t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const v).const_add b
  have hs (l) : HasDerivAt (fun s => E j l * A (ray b v s) l i)
      (E j l * derivativeAt A (ray b v t) v l i) t :=
    ((ht.analytic l i).differentiableAt.hasFDerivAt.comp_hasDerivAt t hd).const_mul _
  have hu : derivativeAt A (ray b v t) v = A (ray b v t) * onRay B b v t := by
    have hv : v = ∑ k, v k • Pi.single k (1 : ℂ) := by ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => arg 2; rw [hv]
    simp only [map_sum, map_smul, ht.ode, onRay, Finset.mul_sum, mul_smul_comm]
  rw [← transpose_mul]
  change deriv (fun s => atRay A E b v s j i) t = (atRay A E b v t * onRay B b v t) j i
  rw [show atRay A E b v t = E * A (ray b v t) from rfl, mul_assoc, ← hu]
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun l _ => hs l).deriv

private theorem frame_link {a : Fin r → ℤ} {J : Operation r} {H A K F : Vec d → Mat r} {B : Chart d r}
    {b c : Vec d} (hf : B.toFractions.Fixed σ) (he : σ ∘ b = c)
    (hb : ∀ᶠ t in 𝓝 b, PresentedAt a J H A B t) (hc : ∀ᶠ t in 𝓝 c, PresentedAt a J K F B t)
    {P Q : Mat r} (h : (P * A b).map σ = Q * F c) (v : Vec d) :
    Link σ (fun t => atRay A P b v t * B.S (ray b v t))
      (fun t => atRay F Q c (σ ∘ v) t * B.S (ray c (σ ∘ v) t)) := by
  have hl := fraction_link B.toFractions hf he hb.self_of_nhds.mem.1 v
  have ho : Link σ (fun t => (onRay B b v t)ᵀ) (fun t => (onRay B c (σ ∘ v) t)ᵀ) := by
    intro i j n
    have hu := related_sum (fun k => (Related.const (v k)).mul (hl (.inr (.inl k), j, i) n)) Finset.univ
    simpa only [onRay, transpose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Chart.K,
      Function.comp_apply] using hu
  obtain ⟨hu, hu'⟩ := solves_ray hb P v
  obtain ⟨hv, hv'⟩ := solves_ray hc Q (σ ∘ v)
  have ht := ho.solution (fun i j => hu j i) (fun i j => hv j i) hu' hv' (by
    simp only [atRay, ray_zero]
    exact congrArg Matrix.transpose h)
  have hs : Link σ (atRay A P b v) (atRay F Q c (σ ∘ v)) := fun i j => ht j i
  exact hs.mul (fun i j => hl (.inl (), i, j))

private theorem link_center {A B : ℂ → Mat r} (h : Link σ A B) : (A 0).map σ = B 0 := by
  ext i j
  simpa only [Matrix.map_apply, iteratedDeriv_zero] using (h i j).jet 0

private theorem link_fixed {A B : Mat r} (h : A.map σ = B) : Link σ (fun _ => A) (fun _ => B) := by
  subst B
  exact fun i j _ => Related.const (A i j)

private theorem slice_link {F G : ℂ → Mat r} (a : Fin r → ℤ) (h : Link σ F G) (h₀ : F 0 = 1) :
    Link σ (fun t => LowerGauge.sliceCoordinates a 1 (F t))
      (fun t => LowerGauge.sliceCoordinates a 1 (G t)) := by
  simp only [LowerGauge.sliceCoordinates, inv_one, one_mul]
  apply Link.inv _ (by simp [h₀])
  intro i j
  let M (U : ℂ → Mat r) : ℂ → Mat r := fun t k l => if a i < a l then U t k l else (1 : Mat r) k l
  have hm : M F 0 = 1 := by ext; simp [M, h₀]
  have hh : Link σ (M F) (M G) := by
    intro k l
    by_cases hl : a i < a l
    · simpa only [M, if_pos hl] using h k l
    simpa only [M, if_neg hl] using link_fixed (σ := σ) (A := (1 : Mat r)) (map_one σ.toRingHom.mapMatrix) k l
  exact hh.inv (by simp [hm]) i j

variable {p : PrimeChart.Pol d} {hp : p ≠ 0} {V : Variation (obj p hp).M r} {J : Operation r}

private def relative (T : ZariskiPresentation (hp := hp) V J) (i : T.I) (x : part p)
    (B : Mat r) (v : Vec d) (t : ℂ) :=
  atRay (inMarking V (T.F i) x) B⁻¹ (coord x) v t * (T.B i).S (ray (coord x) v t)

/-- Right multiplication by the inverse central frame preserves the
filtration in an adapted basis and centers the slice at the identity. -/
private theorem relative_slice (T : ZariskiPresentation (hp := hp) V J)
    {i : T.I} {x : part p} (hx : coord x ∈ (T.B i).domain)
    {B : Mat r} {F : Vec d → Mat r} (hF : Normalized V x B F) (v : Vec d) :
    let G := relative T i x B v
    (G 0).det ≠ 0 ∧ (fun t : ℂ => F (t • v)) =ᶠ[𝓝 0]
      (fun t => LowerGauge.sliceCoordinates V.label 1 (G t * (G 0)⁻¹)) := by
  let G := relative T i x B v
  let U := fun t => G t * (G 0)⁻¹
  have h := T.realizes i x hx
  have hd : (G 0).det ≠ 0 := by
    simp only [G, relative, atRay, ray_zero]
    exact mul_det (mul_det (inv_det hF.basis) h.self_of_nhds.det) hx.2
  have ha : ContinuousAt G 0 := by
    have hs := (solves_ray h B⁻¹ v).1
    have ht (j k) := ((T.B i).analyticAt hx.1 (.inl (), j, k)).comp_of_eq (ray_analytic (coord x) v)
      (ray_zero (coord x) v)
    have hA : ContinuousAt (atRay (inMarking V (T.F i) x) B⁻¹ (coord x) v) 0 :=
      continuousAt_pi.mpr fun j => continuousAt_pi.mpr fun k => (hs j k).continuousAt
    have hS : ContinuousAt (fun t => (T.B i).S (ray (coord x) v t)) 0 :=
      continuousAt_pi.mpr fun j => continuousAt_pi.mpr fun k => (ht j k).continuousAt
    exact hA.mul hS
  have hu₀ : U 0 = 1 := (G 0).mul_nonsing_inv (isUnit_iff_ne_zero.mpr hd)
  have hu : Tendsto U (𝓝 0) (𝓝 1) :=
    hu₀ ▸ (show ContinuousAt U 0 from ha.mul continuousAt_const).tendsto
  have ht : Tendsto (fun t : ℂ => t • v) (𝓝 0) (𝓝 0) := by
    simpa only [zero_smul] using (show Continuous (fun t : ℂ => t • v) from continuous_id.smul continuous_const).tendsto 0
  have he : ∀ᶠ t in 𝓝 0, ∀ q, step V.label (F (t • v)) q = step V.label (G t) q := by
    filter_upwards [ht.eventually hF.flags, (ray_near (coord x) v).eventually h] with t hf hg q
    apply step_cancel hF.basis
    rw [hf.2.2 q, show B * G t = inMarking V (T.F i) x (ray (coord x) v t) *
      (T.B i).S (ray (coord x) v t) by
        simp only [G, relative, atRay, mul_assoc, mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hF.basis)]]
    simpa only [pointAt, ray, add_sub_cancel_left] using (hg.flags q).symm
  have he₀ (q) : step V.label 1 q = step V.label (G 0) q := by
    simpa only [zero_smul, hF.zero] using he.self_of_nhds q
  have hstep (t q) : step V.label (U t) q = step V.label (G t) q := by
    calc
      _ = (U t).mulVec '' step V.label 1 q := by rw [← step_mul, mul_one]
      _ = step V.label (G t) q := by
        rw [he₀, ← step_mul, show U t = G t * (G 0)⁻¹ from rfl, mul_assoc,
          nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), mul_one]
  refine ⟨hd, ?_⟩
  filter_upwards [he, ht.eventually hF.flags,
    hu.eventually (LowerGauge.eventually_sliceCoordinates V.label (C := 1) (by simp))] with t he hf hk
  apply LowerGauge.eq_of_lower_step_eq (C := 1) (by simp) hf.1 hk.1 hf.2.1 hk.2.1
  intro q
  rw [one_mul, he, ← hstep]
  exact (hk.2.2 q).symm

/-- The same transport compares every directional jet in every adapted basis. -/
theorem ZariskiPresentation.transport_jets (T : ZariskiPresentation (hp := hp) V J)
    {x y : part p} (hf : T.Fixed σ) (he : σ ∘ coord x = coord y) :
    ∀ (B : Mat r) (F : Vec d → Mat r), Normalized V x B F →
      ∃ G, Normalized V y (T.transport x y σ * B.map σ) G ∧
        ∀ v i j k, σ (rayJet F v i j k) = rayJet G (σ ∘ v) i j k := by
  intro B F hF
  let C := T.transport x y σ * B.map σ
  have hC : C.det ≠ 0 := mul_det (T.transport_det hf he) (det_map_equiv hF.basis)
  have hs (q) : step V.label C q = step V.label (V.H y y) q := by
    have hb : step V.label B q = step V.label (V.H x x) q := by
      simpa only [hF.zero, mul_one, shift_zero] using hF.flags.self_of_nhds.2.2 q
    unfold C
    rw [step_mul, step_map_equiv, hb, ← step_map_equiv, ← step_mul, T.transport_flags hf he q]
  obtain ⟨G, hG⟩ := exists_normalized V y hC hs
  obtain ⟨l, hl⟩ := T.cover x
  have hl' := (T.B l).mem_conjugate (hf.1 l) he hl
  have hcenter : (B⁻¹ * inMarking V (T.F l) x (coord x)).map σ = C⁻¹ * inMarking V (T.F l) y (coord y) := by
    have hk : C * (B⁻¹ * T.F l x).map σ = T.F l y := by
      unfold C
      rw [mul_assoc, ← mul_map_equiv, mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hF.basis),
        T.transport_mul hf he hl]
    rw [inMarking_center, inMarking_center, ← hk, nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hC)]
  refine ⟨G, hG, fun v i j k => ?_⟩
  have hh : Link σ (relative T l x B v) (relative T l y C (σ ∘ v)) :=
    frame_link (hf.1 l) he (T.realizes l x hl) (T.realizes l y hl') hcenter v
  obtain ⟨hd, hx⟩ := relative_slice T hl hF v
  obtain ⟨_, hy⟩ := relative_slice T hl' hG (σ ∘ v)
  have ht := hh.mul ((link_fixed (link_center hh)).inv hd)
  have hu := slice_link V.label ht (mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd))
  exact ((hu i j).congr (hx.mono fun _ h => congrArg (fun M : Mat r => M i j) h.symm)
    (hy.mono fun _ h => congrArg (fun M : Mat r => M i j) h.symm)).jet k

theorem ZariskiPresentation.transport_matches (T : ZariskiPresentation (hp := hp) V J)
    {x y : part p} {σ : ArithmeticAut} (he : σ ∘ coord x = coord y) :
    Matches V x V y σ (T.transport x y σ.toRingEquiv) :=
  T.transport_jets (T.fixed_arithmetic σ) he

/-- A finite presentation supplies joint comparison without a visibility hypothesis. -/
theorem ZariskiPresentation.compares (T : ZariskiPresentation (hp := hp) V J) : ComparesWith V J := by
  intro σ x y he
  have hf := T.fixed_arithmetic σ
  exact ⟨T.transport x y σ.toRingEquiv, T.transport_det hf he.symm,
    T.transport_intertwines hf he.symm, T.transport_matches he.symm⟩

end
end ZilberPink.Coordinates.Descent
