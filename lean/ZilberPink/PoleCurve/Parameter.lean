import ZilberPink.BBTIndexTuple
import ZilberPink.PointBounds.ScalarHeight
import ZilberPink.PoleCurve.Limits
import Mathlib.Algebra.Polynomial.Bivariate
import ZilberPink.PoleCurve.Interpolation

/-!
# A parameter with prescribed limits on an arithmetic curve
-/

/-!
## Arithmetic scalar functions on smooth curves
-/

namespace ZilberPink.Legendre.CM.PoleLimits

open Set Coordinates MvPolynomial Node.HeckeTarget
open private ConjugateCount.ratio ConjugateCount.line_relation from ZilberPink.PointBounds.ScalarHeight
noncomputable section
variable {B : ModelObj} {hb : B.M.StableOverAlgebraics} {f g : B.X → ℂ}

def Scalar (hb : B.M.StableOverAlgebraics) (f : B.X → ℂ) : Prop :=
  B.M.RegularInCharts (AffineLine.model ∅) (fun x => AffineLine.of (f x) (by simp)) ∧
    ∀ σ x, f (hb.act σ x) = σ (f x)

private theorem regular_of_ratio (hf : ∀ (x : B.X) j, B.M.rep x j ≠ 0 →
    ∃ (U : Set B.X) (a b : PrimeChart.Pol B.n), IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U,
      eval (B.M.chart j y) b ≠ 0 ∧ f y = eval (B.M.chart j y) a / eval (B.M.chart j y) b) :
    B.M.RegularInCharts (AffineLine.model ∅) (fun x => AffineLine.of (f x) (by simp)) := by
  intro x
  obtain ⟨j, hj⟩ : ∃ j, B.M.rep x j ≠ 0 := by
    by_contra! h
    exact B.M.nonzero x (funext h)
  obtain ⟨U, a, b, hU, hx, h⟩ := hf x j hj
  refine ⟨{y | B.M.rep y j ≠ 0} ∩ U, j, 0, ![1, a], ![1, b], (B.M.isOpen_chartDomain j).inter hU, ⟨hj, hx⟩, ?_⟩
  intro y hy
  refine ⟨hy.1, one_ne_zero, fun i => ?_⟩
  rw [AffineLine.chart_zero, AffineLine.coord_of]
  fin_cases i
  · simp
  exact h y hy.2

private theorem Scalar.ratio (hf : Scalar hb f) {x : B.X} {j : Fin B.n} (hj : B.M.rep x j ≠ 0) :
    ∃ (U : Set B.X) (a b : PrimeChart.Pol B.n), IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U,
      eval (B.M.chart j y) b ≠ 0 ∧ f y = eval (B.M.chart j y) a / eval (B.M.chart j y) b :=
  ConjugateCount.ratio hf.1 hj

theorem Scalar.inv (hf : Scalar hb f) (hn : ∀ x, f x ≠ 0) : Scalar hb (fun x => (f x)⁻¹) := by
  refine ⟨regular_of_ratio ?_, fun σ x => by simp only [hf.2, map_inv₀]⟩
  intro x j hj
  obtain ⟨U, a, b, ho, hx, h⟩ := hf.ratio hj
  refine ⟨U, b, a, ho, hx, fun y hy => ?_⟩
  obtain ⟨_, he⟩ := h y hy
  exact ⟨fun e => hn y (by rw [he, e, zero_div]), by simp only [he, inv_div]⟩

theorem Scalar.restrict {Y : Subvariety B.X} (hf : Scalar hb f) (L : Spread.OpenModel B hb Y) :
    Scalar L.stable (f ∘ L.val) :=
  ⟨hf.1.comp L.regular, fun σ x => by simp only [Function.comp_apply, L.act_val, hf.2]⟩

theorem Scalar.poly {n : ℕ} {u : B.X → Fin n → ℂ}
    (hu : ∀ i, Scalar hb (fun x => u x i)) (P : MvPolynomial (Fin n) Coeff) :
    Scalar hb (fun x => aeval (u x) P) := by
  refine ⟨regular_of_ratio ?_, fun σ x => ?_⟩
  · intro x j hj
    choose U a b ho hx h using fun i => (hu i).ratio hj
    let T := ⋂ i, U i
    obtain ⟨p, q, hp⟩ := ProjectiveModel.ratio_of_polynomial T (B.M.chart j) u
      (fun i => ⟨a i, b i, fun y hy => h i y (mem_iInter.mp hy i)⟩) (P.map (algebraMap Coeff ℂ))
    refine ⟨T, p, q, isOpen_iInter_of_finite ho, mem_iInter.mpr hx, fun y hy => ?_⟩
    simpa only [eval_map, aeval_def] using hp y hy
  have he : u (hb.act σ x) = σ ∘ u x := funext fun i => (hu i).2 σ x
  change aeval (u (hb.act σ x)) P = σ (aeval (u x) P)
  rw [he]
  exact (MvPolynomial.comp_aeval_apply (u x) σ.toAlgHom P).symm

theorem Scalar.pair (hf : Scalar hb f) (hg : Scalar hb g) (P : MvPolynomial (Fin 2) Coeff) :
    Scalar hb (fun x => aeval ![f x, g x] P) := by
  apply Scalar.poly
  intro i; fin_cases i
  · exact hf
  exact hg

theorem Scalar.shear (hf : Scalar hb f) (hg : Scalar hb g) (c d : Coeff) :
    Scalar hb (fun x => f x + (c:ℂ)*g x - d) := by
  have he : (fun x => aeval ![f x, g x] (X 0 + C c * X 1 - C d)) =
      (fun x => f x + (c:ℂ)*g x - d) := by
    funext x
    simp [map_add, map_mul, map_sub]
  rw [← he]
  exact hf.pair hg _

theorem Scalar.relation (hf : Scalar hb f) (hg : Scalar hb g) (hd : sdim (whole B.X) ≤ 1) :
    ∃ F : MvPolynomial (Fin 2) Coeff, F ≠ 0 ∧ ∀ x, aeval ![f x, g x] F = 0 := by
  obtain ⟨p, hp, he⟩ := ConjugateCount.line_relation hf.1 hg.1 hd
  let S := range (fun x => ![f x, g x])
  have hi : PrimeChart.ArithmeticProjection.Invariant S := by
    rintro σ _ ⟨x, rfl⟩
    refine ⟨hb.act σ x, ?_⟩
    ext i; fin_cases i
    · exact hf.2 σ x
    exact hg.2 σ x
  obtain ⟨g', hga, hn, hh⟩ := hi.nonzero_equation hp (by rintro _ ⟨x, rfl⟩; exact he x)
  obtain ⟨G, rfl⟩ := Chow.exists_algebraic_lift hga
  refine ⟨G, fun h => hn (by rw [h, map_zero]), fun x => ?_⟩
  simpa only [eval_map, aeval_def] using hh _ (mem_range_self x)

theorem Scalar.fiber (hf : Scalar hb f) (hg : Scalar hb g) (a : Coeff)
    (h : ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x, C < ‖f x‖ → ‖g x-(a:ℂ)‖ < ε) :
    ∃ F : Fiber, (∀ i, F.a i = (a:ℂ)) ∧ ∀ x, F.On (f x) (g x) := by
  have hr : B.M.RegularInCharts (TriangleCusp.target 2).M
      (fun x => TriangleCusp.into ![f x, g x]) := by
    apply PeriodAffine.regular_tuple
    intro i; fin_cases i
    · exact hf.1
    exact hg.1
  obtain ⟨F, hF, he⟩ := exists_fiber_of_limits isClosed_univ (fun x => (f x, g x)) hr
    (by rintro σ _ ⟨x, _, rfl⟩; exact ⟨hb.act σ x, mem_univ _, Prod.ext (hf.2 σ x) (hg.2 σ x)⟩)
    (finite_singleton (a:ℂ)) (by rintro _ rfl; exact mem_algebraicClosure_iff.mp a.property) (by
      intro ε hε
      obtain ⟨C, hC⟩ := h ε hε
      exact ⟨C, fun x _ hx => ⟨(a:ℂ), rfl, hC x hx⟩⟩)
  exact ⟨F, fun i => hF.subset (mem_range_self i), fun x => he x (mem_univ x)⟩

end
end ZilberPink.Legendre.CM.PoleLimits

/-!
## Compressing two prescribed scalar limits into one

Divide a plane relation by the largest power of the vanishing coordinate.
At zero this gives a nonzero algebraic equation for every finite limit of
the other coordinate. A monic projection can then distinguish a prescribed
pair of limits and prevent escape to infinity when the projection is bounded.
-/

namespace ZilberPink.Legendre.CM.PoleLimits

open Set Coordinates Filter Topology Polynomial Node.HeckeTarget
noncomputable section

private theorem plane_value (F : MvPolynomial (Fin 2) Coeff) (x y : ℂ) :
    planeValue ((Bivariate.equivMvPolynomial Coeff).symm F) x y =
      MvPolynomial.aeval ![x, y] F := by
  let φ := (Bivariate.equivMvPolynomial Coeff).symm
  have h : (eval₂RingHom (baseEval x) y).comp φ.toRingHom =
      (MvPolynomial.aeval (R := Coeff) ![x, y]).toRingHom := by
    ext i
    · simp [φ, baseEval]
    fin_cases i <;> simp [φ, baseEval]
  exact DFunLike.congr_fun h F

private theorem remove_power {P : Polynomial (Polynomial Coeff)} (hP : P ≠ 0) :
    ∃ Q : Polynomial (Polynomial Coeff), Q.coeff 0 ≠ 0 ∧
      ∀ x y : ℂ, y ≠ 0 → planeValue P x y = 0 → planeValue Q x y = 0 := by
  let n := P.natTrailingDegree
  have hd : X ^ n ∣ P := X_pow_dvd_iff.mpr (fun _ h => coeff_eq_zero_of_lt_natTrailingDegree h)
  obtain ⟨Q, hQ⟩ := hd
  refine ⟨Q, ?_, ?_⟩
  · have ht : P.coeff n ≠ 0 := trailingCoeff_nonzero_iff_nonzero.mpr hP
    rw [hQ, mul_comm] at ht
    simpa only [coeff_mul_X_pow', le_refl, if_true, Nat.sub_self] using ht
  intro x y hy h
  rw [hQ, planeValue, eval₂_mul, eval₂_pow, eval₂_X] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hy)

theorem limits_of_relation {A : Type} {s f : A → ℂ} {F : MvPolynomial (Fin 2) Coeff}
    (hF : F ≠ 0) (h : ∀ x, MvPolynomial.aeval ![f x, s x] F = 0) (hne : ∀ x, s x ≠ 0) :
    ∃ E : Set ℂ, E.Finite ∧ (∀ a ∈ E, IsAlgebraic ℚ a) ∧
      ∀ (l : Filter A) [l.NeBot] {a : ℂ}, Tendsto s l (𝓝 0) → Tendsto f l (𝓝 a) → a ∈ E := by
  let P := (Bivariate.equivMvPolynomial Coeff).symm F
  have hP : P ≠ 0 := by simpa [P] using hF
  obtain ⟨Q, hQ, he⟩ := remove_power hP
  have hz (x) : planeValue Q (f x) (s x) = 0 :=
    he _ _ (hne x) ((plane_value F _ _).trans (h x))
  refine ⟨(Q.coeff 0).rootSet ℂ, rootSet_finite _ _, ?_, ?_⟩
  · intro a ha
    by_contra hn
    exact Transcendental.algebraicClosure hn ⟨_, hQ, aeval_eq_zero_of_mem_rootSet ha⟩
  intro l _ a hs hf
  have ht := ((continuous_planeValue Q).tendsto (a, 0)).comp (hf.prodMk_nhds hs)
  have he' : planeValue Q a 0 = 0 :=
    tendsto_nhds_unique_of_eventuallyEq ht tendsto_const_nhds (Eventually.of_forall hz)
  rw [planeValue, eval₂_at_zero] at he'
  exact (mem_rootSet_of_ne hQ).mpr he'

variable {B : ModelObj} {hb : B.M.StableOverAlgebraics} {s f g : B.X → ℂ}

theorem Scalar.limits (hs : Scalar hb s) (hf : Scalar hb f)
    (hd : sdim (whole B.X) ≤ 1) (hne : ∀ x, s x ≠ 0) :
    ∃ E : Set ℂ, E.Finite ∧ (∀ a ∈ E, IsAlgebraic ℚ a) ∧
      ∀ (l : Filter B.X) [l.NeBot] {a : ℂ}, Tendsto s l (𝓝 0) → Tendsto f l (𝓝 a) → a ∈ E := by
  obtain ⟨F, hF, he⟩ := hf.relation hs hd
  exact limits_of_relation hF he hne

theorem Scalar.limit_alg (hs : Scalar hb s) (hf : Scalar hb f)
    (hd : sdim (whole B.X) ≤ 1) (hne : ∀ x, s x ≠ 0)
    {l : Filter B.X} [l.NeBot] {a : ℂ} (hs₀ : Tendsto s l (𝓝 0)) (hfa : Tendsto f l (𝓝 a)) :
    IsAlgebraic ℚ a := by
  obtain ⟨E, _, ha, h⟩ := hs.limits hf hd hne
  exact ha a (h l hs₀ hfa)

/-- Along every approach to the vanishing locus of `s`, one scalar
detects the two prescribed limits simultaneously. -/
theorem compress (hd : sdim (whole B.X) ≤ 1) (hs : Scalar hb s)
    (hf : Scalar hb f) (hg : Scalar hb g) (hne : ∀ x, s x ≠ 0) (a b : Coeff) :
    ∃ v : B.X → ℂ, Scalar hb v ∧ ∀ (l : Filter B.X) [l.NeBot], Tendsto s l (𝓝 0) →
      (Tendsto v l (𝓝 0) ↔ Tendsto f l (𝓝 (a : ℂ)) ∧ Tendsto g l (𝓝 (b : ℂ))) := by
  obtain ⟨E, hE, _, he⟩ := hs.limits hf hd hne
  obtain ⟨G, hG, _, hg'⟩ := hs.limits hg hd hne
  let slope := fun p : ℂ × ℂ => (p.1 - a) / (p.2 - b)
  have hD := ((hE.prod hG).image slope).preimage (f := fun n : ℕ => (n : ℂ)) Nat.cast_injective.injOn
  obtain ⟨F, hF, heq⟩ := hf.relation hg hd
  obtain ⟨n, P, hn, hP, hp⟩ := rotate hF a b hD.toFinset
  let v := fun x => f x - a - (n : ℂ) * (g x - b)
  have hv : Scalar hb v := by
    have he : v = fun x => f x + (↑(-(n : Coeff)) : ℂ) * g x - (↑(a - n * b) : ℂ) := by
      funext x
      change f x - a - (n : ℂ) * (g x - b) = f x + -(n : ℂ) * g x - ((a : ℂ) - n * b)
      ring
    rw [he]
    exact hf.shear hg _ _
  have hv' (x) : planeValue P (v x) (g x) = 0 := (hp _ _).mp (heq x)
  obtain ⟨A, d, _, hA⟩ := monic_plane_growth hP
  have hrec {l : Filter B.X} {y : ℂ} (hl : Tendsto v l (𝓝 0)) (hy : Tendsto g l (𝓝 y)) :
      Tendsto f l (𝓝 ((a : ℂ) + n * (y - b))) := by
    have h := (hl.add_const (a : ℂ)).add ((hy.sub_const (b : ℂ)).const_mul (n : ℂ))
    rw [zero_add] at h
    convert h using 1
    ext x
    unfold v
    ring
  refine ⟨v, hv, fun l _ hl => ⟨fun hl' => ?_, ?_⟩⟩
  · have hc : ∀ᶠ x in l, g x ∈ Metric.closedBall 0 A := by
      filter_upwards [hl'.eventually (Metric.ball_mem_nhds 0 zero_lt_one)] with x hx
      have hnorm : ‖v x‖ ≤ 1 := by simpa using (Metric.mem_ball.mp hx).le
      simpa [Metric.mem_closedBall, max_eq_right hnorm] using hA _ _ (hv' x)
    have hy : Tendsto g l (𝓝 (b : ℂ)) := by
      apply (isCompact_closedBall 0 A).tendsto_nhds_of_unique_mapClusterPt hc
      intro y _ h
      obtain ⟨u, hu, hy⟩ := mapClusterPt_iff_ultrafilter.mp h
      have hz := hrec (hl'.mono_left hu) hy
      have hx := he u (hl.mono_left hu) hz
      have hy' := hg' u (hl.mono_left hu) hy
      by_contra hne
      apply hn
      refine hD.mem_toFinset.mpr ⟨(_, y), ⟨hx, hy'⟩, ?_⟩
      change ((a : ℂ) + n * (y - b) - a) / (y - b) = n
      rw [add_sub_cancel_left, mul_div_cancel_right₀ _ (sub_ne_zero.mpr hne)]
    exact ⟨by simpa using hrec hl' hy, hy⟩
  rintro ⟨hx, hy⟩
  simpa [v] using (hx.sub_const (a : ℂ)).sub ((hy.sub_const (b : ℂ)).const_mul (n : ℂ))

end
end ZilberPink.Legendre.CM.PoleLimits

/-!
## Meromorphic pole coordinates on arithmetic curves

Off the zeros of the denominator the quotient is an arithmetic regular
function. Its large values ensure that it is nonconstant on this open.
At the finitely many deleted points the convention of division by zero
makes the pole equations vacuous.
-/

namespace ZilberPink.Legendre.CM.PoleLimits

open Set Coordinates MvPolynomial Node.HeckeTarget Filter
open scoped Topology
noncomputable section

variable {B : ModelObj} {hb : B.M.StableOverAlgebraics} {u v : B.X → ℂ}

theorem meromorphic (hd : sdim (whole B.X) ≤ 1) (hu : Scalar hb u) (hv : Scalar hb v)
    {n : ℕ} (hn : 0 < n) (F : MvPolynomial (Fin 2) Coeff)
    {l : Filter B.X} [l.NeBot] (ht : Tendsto (fun x => ‖poleValue n F (u x) (v x)‖) l atTop)
    (hu' : Tendsto u l (𝓝 0)) :
    let t := fun x => poleValue n F (u x) (v x)
    (∀ w, {x | t x = w}.Finite) ∧
      ∀ g : B.X → ℂ, Scalar hb g → ∀ a : Coeff,
        (∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ x, C < ‖t x‖ → ‖g x - (a : ℂ)‖ < ε) →
        ∃ G : Fiber, (∀ i, G.a i = (a : ℂ)) ∧ ∀ x, G.On (t x) (g x) := by
  intro t
  let U := {x | u x ≠ 0}
  have hz (x) (h : u x = 0) : t x = 0 := by simp [t, poleValue, h, zero_pow hn.ne']
  have hlarge (C : ℝ) : ∃ x ∈ U, C < ‖t x‖ := by
    obtain ⟨x, hx⟩ := (ht.eventually (eventually_gt_atTop (max C 0))).exists
    change max C 0 < ‖t x‖ at hx
    refine ⟨x, fun h => ?_, (le_max_left ..).trans_lt hx⟩
    rw [hz x h, norm_zero] at hx
    exact hx.not_ge (le_max_right ..)
  obtain ⟨y, hy, _⟩ := hlarge 0
  have hunc : ¬∃ w, ∀ x, u x = w := by
    rintro ⟨w, he⟩
    rw [show u = fun _ => w from funext he] at hu'
    exact hy ((he y).trans (tendsto_nhds_unique tendsto_const_nhds hu'))
  have hfin : {x | u x = 0}.Finite := ConjugateCount.scalar_finite_fiber hu.1 hd hunc 0
  letI := B.M.t1
  have ho : IsOpen U := hfin.isClosed.isOpen_compl
  letI := B.irreducible_openPart ho ⟨y, hy⟩
  let A := B.openPart ho
  let j : A.X → B.X := Subtype.val
  have hs : A.M.StableOverAlgebraics := by
    intro σ x
    obtain ⟨c, hc, he⟩ := hb.act_spec σ x.val
    have hm : hb.act σ x.val ∈ U := by
      change u (hb.act σ x.val) ≠ 0
      rw [hu.2, map_ne_zero]
      exact x.property
    exact ⟨⟨_, hm⟩, c, hc, he⟩
  have hj : A.M.SameCoordinates B.M j := B.M.sameCoordinates_restrictOpen ho
  have hdim : sdim (whole A.X) ≤ 1 := by
    have hr : IsOpen (range j) := by rwa [show range j = U from Subtype.range_coe]
    have he := (hj.smoothOfDim hr B.smooth.2).eq_height
    unfold sdim
    rw [← he]
    exact hd
  have hr (g : B.X → ℂ) (hg : Scalar hb g) : Scalar hs (g ∘ j) :=
    ⟨hg.1.comp hj.regular, fun σ x => by simp only [Function.comp_apply, hj.act_eq hs hb, hg.2]⟩
  have hf : Scalar hs (t ∘ j) := by
    have hi := (hr u hu).inv fun x => x.property
    have hF := ((hr u hu).pair (hr v hv) F).pair hi (X 0 * X 1 ^ n)
    simpa only [Function.comp_def, t, poleValue, map_mul, map_pow, aeval_X, Matrix.cons_val_zero,
      Matrix.cons_val_one, div_eq_mul_inv, inv_pow] using hF
  constructor
  · have htnc : ¬∃ w, ∀ x, (t ∘ j) x = w := by
      rintro ⟨w, hw⟩
      obtain ⟨x, hx, h⟩ := hlarge ‖w‖
      rw [show t x = w from hw ⟨x, hx⟩] at h
      exact lt_irrefl _ h
    intro w
    have hw : {x | (t ∘ j) x = w}.Finite :=
      ConjugateCount.scalar_finite_fiber hf.1 hdim htnc w
    refine (hfin.union (hw.image j)).subset ?_
    intro x hx
    by_cases he : u x = 0
    · exact Or.inl he
    exact Or.inr ⟨⟨x, he⟩, hx, rfl⟩
  intro g hg a ha
  obtain ⟨G, hG, he⟩ := hf.fiber (hr g hg) a (by
    intro ε hε
    obtain ⟨C, hC⟩ := ha ε hε
    exact ⟨C, fun x => hC (j x)⟩)
  refine ⟨G, hG, fun x => ?_⟩
  by_cases h : u x = 0
  · exact fun ht => (ht (hz x h)).elim
  exact he ⟨x, h⟩

end
end ZilberPink.Legendre.CM.PoleLimits

/-!
## A finite-fiber parameter for one prescribed tuple of limits

Choose a plane projection remembering the tuple at a zero of the first
scalar. Give this projection a single pole. Convergence toward the
specified tuple now holds whenever the auxiliary parameter tends to
infinity. It gives polynomial equations with the required initial roots.
-/

namespace ZilberPink.Legendre.CM.PoleLimits

open Set Filter Node.HeckeTarget
open scoped Topology
noncomputable section

open Coordinates
variable {B : ModelObj} {hb : B.M.StableOverAlgebraics}

private theorem exists_detector {s v : B.X → ℂ}
    (hd : sdim (whole B.X) ≤ 1) (hs : Scalar hb s) (hv : Scalar hb v) (hne : ∀ x, s x ≠ 0)
    {l : Filter B.X} [l.NeBot] (hs' : Tendsto s l (𝓝 0)) (hv' : Tendsto v l (𝓝 0)) :
    ∃ t : B.X → ℂ, (∀ w, {x | t x = w}.Finite) ∧
      ∀ (g : B.X → ℂ), Scalar hb g → ∀ a : Coeff,
        (∀ (m : Filter B.X) [m.NeBot], Tendsto s m (𝓝 0) → Tendsto v m (𝓝 0) →
          Tendsto g m (𝓝 (a:ℂ))) →
        ∃ G : Fiber, (∀ i, G.a i = (a:ℂ)) ∧ ∀ x, G.On (t x) (g x) := by
  obtain ⟨Q, hQ, he⟩ := hs.relation hv hd
  obtain ⟨q, P, _, hP, hp⟩ := rotate hQ 0 0 ∅
  let u := fun x => s x - (q:ℂ)*v x
  have hu : Scalar hb u := by
    simpa [u, sub_eq_add_neg] using hs.shear hv (-(q:Coeff)) 0
  have heq (x) : planeValue P (u x) (v x) = 0 := by
    simpa [planeValue, baseEval, u] using (hp _ _).mp (he x)
  have hz (x) (h : u x = 0) : v x ≠ 0 := by
    intro h'
    exact hne x (by simpa only [u, h', mul_zero, sub_zero] using h)
  have hu' : Tendsto u l (𝓝 0) := by
    simpa only [mul_zero, sub_zero] using hs'.sub (hv'.const_mul (q:ℂ))
  obtain ⟨n, F, hn, ht, hm⟩ := pole_tendsto hP heq hz hu' hv'
  obtain ⟨htf, hg⟩ := meromorphic hd hu hv hn F ht hu'
  refine ⟨_, htf, fun g hg' a ha => hg g hg' a (uniform_of_limits ht ?_)⟩
  intro m _ htm
  obtain ⟨hu₀, hv₀⟩ := hm m htm
  apply ha m _ hv₀
  simpa only [u, mul_zero, add_zero, sub_add_cancel] using hu₀.add (hv₀.const_mul (q:ℂ))

theorem exists_parameter (hd : sdim (whole B.X) ≤ 1)
    {s f g h : B.X → ℂ} (hs : Scalar hb s) (hf : Scalar hb f) (hg : Scalar hb g) (hh : Scalar hb h)
    (hne : ∀ x, s x ≠ 0) {a b c : Coeff} (l : Filter B.X) [l.NeBot] (hs' : Tendsto s l (𝓝 0))
    (hf' : Tendsto f l (𝓝 (a:ℂ))) (hg' : Tendsto g l (𝓝 (b:ℂ))) (hh' : Tendsto h l (𝓝 (c:ℂ))) :
    ∃ (t : B.X → ℂ) (Z H F G : Fiber), (∀ w, {x | t x = w}.Finite) ∧ (∀ i, Z.a i = 0) ∧
      (∀ i, H.a i = (a:ℂ)) ∧ (∀ i, F.a i = (b:ℂ)) ∧ (∀ i, G.a i = (c:ℂ)) ∧
      ∀ x, Z.On (t x) (s x) ∧ H.On (t x) (f x) ∧ F.On (t x) (g x) ∧ G.On (t x) (h x) := by
  obtain ⟨r, hr, hr'⟩ := compress hd hs hf hg hne a b
  obtain ⟨v, hv, hv'⟩ := compress hd hs hr hh hne 0 c
  have hv₀ : Tendsto v l (𝓝 0) := (hv' l hs').mpr ⟨(hr' l hs').mpr ⟨hf', hg'⟩, hh'⟩
  have hall (m : Filter B.X) [m.NeBot] (h₁ : Tendsto s m (𝓝 0)) (h₂ : Tendsto v m (𝓝 0)) :
      (Tendsto f m (𝓝 (a:ℂ)) ∧ Tendsto g m (𝓝 (b:ℂ))) ∧ Tendsto h m (𝓝 (c:ℂ)) := by
    obtain ⟨h₃, h₄⟩ := (hv' m h₁).mp h₂
    exact ⟨(hr' m h₁).mp h₃, h₄⟩
  obtain ⟨t, ht, hdet⟩ := exists_detector hd hs hv hne hs' hv₀
  obtain ⟨Z, hZ, hZ'⟩ := hdet s hs 0 (fun _ _ h₁ _ => h₁)
  obtain ⟨H, hH, hH'⟩ := hdet f hf a (fun m _ h₁ h₂ => (hall m h₁ h₂).1.1)
  obtain ⟨F, hF, hF'⟩ := hdet g hg b (fun m _ h₁ h₂ => (hall m h₁ h₂).1.2)
  obtain ⟨G, hG, hG'⟩ := hdet h hh c (fun m _ h₁ h₂ => (hall m h₁ h₂).2)
  exact ⟨t, Z, H, F, G, ht, hZ, hH, hF, hG, fun x => ⟨hZ' x, hH' x, hF' x, hG' x⟩⟩

end
end ZilberPink.Legendre.CM.PoleLimits
