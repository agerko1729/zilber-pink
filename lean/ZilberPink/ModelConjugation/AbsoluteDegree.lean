import ZilberPink.ArithmeticTransport.GroundField
import ZilberPink.ModelConjugation.Orbits
import ZilberPink.ModelConjugation.Factors
import ZilberPink.CodimensionTestArithmetic
import ZilberPink.TernaryDescent.Tests

/-!
# Absolute degree of a tuple of algebraic coefficients

Fixing finitely many complex parameters costs a constant factor
independent of the tuple and of its length.
-/

namespace ZilberPink.ConjugateCount

open Set Coordinates
noncomputable section

private theorem finite_absolute_scalar {z : ℂ} (h : IsAlgebraic ℚ z) :
    (scalarOrbit ∅ z).Finite := by
  obtain ⟨p, hp, hz⟩ := h
  apply (Polynomial.finite_setOf_isRoot (Polynomial.map_ne_zero (f := algebraMap ℚ ℂ) hp)).subset
  rintro _ ⟨σ, _, rfl⟩
  change (p.map (algebraMap ℚ ℂ)).eval (σ z) = 0
  rw [Polynomial.eval_map]
  exact (Polynomial.aeval_algHom_apply σ.toRingHom.toRatAlgHom z p).trans (by rw [hz, map_zero])

theorem absolute_degree_retained (S : Finset ℂ) :
    ∃ C : ℕ, ∀ (n : ℕ) (v : Vec n), (∀ i, IsAlgebraic ℚ (v i)) →
      relDegree ∅ v ≤ C * relDegree S v := by
  classical
  obtain ⟨T, hT, h⟩ := Specialization.algebraic_parameters S
  let f := fun (σ : ℂ ≃+* ℂ) (x : T) => σ x.val
  have hf : (range f).Finite := by
    apply (Set.Finite.pi' (fun x : T => finite_absolute_scalar (hT x.val x.property))).subset
    rintro _ ⟨σ, rfl⟩ x
    exact ⟨σ, by simp, rfl⟩
  choose g hg using fun x : range f => x.property
  refine ⟨(range f).ncard, fun n v hv => ?_⟩
  let A := tupleOrbit (↑(∅ : Finset ℂ)) v
  let B := tupleOrbit (S : Set ℂ) v
  have hB : B.Finite := tupleOrbit_finite fun i =>
    (finite_absolute_scalar (hv i)).subset (scalarOrbit_anti (empty_subset _) _)
  let w := fun t : (range f) × B => (g t.1) ∘ t.2.val
  have hcov : A ⊆ range w := by
    rintro _ ⟨σ, _, rfl⟩
    let j : range f := ⟨f σ, mem_range_self σ⟩
    let ρ := g j
    let η := σ.trans ρ.symm
    obtain ⟨τ, hτ⟩ := h η (fun c hc => by
      change ρ.symm (σ c) = c
      rw [← show ρ c = σ c from congrFun (hg j) ⟨c, hc⟩, ρ.symm_apply_apply])
    have hm : η ∘ v ∈ B := by
      refine ⟨η.trans τ.toRingEquiv.symm, fun c hc => ?_, ?_⟩
      · change τ.symm (η c) = c
        rw [← hτ c hc, τ.symm_apply_apply]
      · funext i
        change τ.symm (η (v i)) = η (v i)
        exact ArithmeticAut.fix τ.symm ((hv i).algHom η.toRingHom.toRatAlgHom)
    exact ⟨(j, ⟨_, hm⟩), funext fun i => ρ.apply_symm_apply (σ (v i))⟩
  letI := hf.fintype
  letI := hB.fintype
  have hA : A.Finite := (finite_range w).subset hcov
  rw [←(relDegree_orbit_of_countable hA.countable).2, ←(relDegree_orbit_of_countable hB.countable).2]
  apply (ncard_le_ncard hcov (finite_range w)).trans
  rw [← image_univ]
  exact (ncard_image_le (finite_univ)).trans_eq (by rw [ncard_univ, Nat.card_prod]; rfl)

end
end ZilberPink.ConjugateCount

namespace ZilberPink.Coordinates.ModelConjugation

open Set MvPolynomial ConjugateCount
noncomputable section

/-- A tuple containing all nonzero coefficients of some homogeneous
equations for the member in the given projective model. -/
def AlgebraicEquations (B : ModelObj) (Y : Subvariety B.X) {n : ℕ} (v : Vec n) : Prop :=
  (∀ i, IsAlgebraic ℚ (v i)) ∧ ∃ F : Finset (PrimeChart.Pol B.n),
    (∀ p ∈ F, (∃ d, p.IsHomogeneous d) ∧ ∀ m ∈ p.support, p.coeff m ∈ range v) ∧
    ∀ x, x ∈ (Y : Set B.X) ↔ ∀ p ∈ F, eval (B.M.rep x) p = 0

theorem exists_algebraic_orbit_tuple {B : ModelObj} (ha : B.M.StableOverAlgebraics)
    (S : Finset ℂ) (hS : ∀ σ, Fix σ S → Nonempty (Action B σ))
    (Y : Subvariety B.X) (hY : Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X))
    (hc : (orbit B S Y).Countable) :
    ∃ (n : ℕ) (v : Vec n), AlgebraicEquations B Y v ∧ (orbit B S Y).ncard = relDegree S v := by
  classical
  obtain ⟨n, v, F, hF, he, h⟩ := exists_orbit_tuple (B := B) Y
  have hv (i) : IsAlgebraic ℚ (v i) := by
    apply algebraic_of_finite_orbit
    apply (finite_singleton (v i)).subset
    rintro _ ⟨σ, rfl⟩
    let A : Action B σ.toRingEquiv := ⟨ha.act σ, ha.act_spec σ⟩
    let D : Action B (.refl ℂ) := .ofField (e := .refl _) (fun _ => rfl)
    have hA : A.var Y = Y := SetLike.coe_injective (ha.image_eq_of_definedOverAlgebraics hY σ)
    have hD : D.var Y = Y := SetLike.coe_injective (image_id _)
    exact congrFun ((h _ _ A D).mp (hA.trans hD.symm)) i
  let O := orbit B S Y
  let R := tupleOrbit (S : Set ℂ) v
  choose σ hs A hA using fun z : O => z.property
  let f : O → R := fun z => ⟨σ z ∘ v, σ z, hs z, rfl⟩
  have hi : Function.Injective f := by
    intro x y hxy
    apply Subtype.ext
    have ht := (h _ _ (A x) (A y)).mpr (congrArg Subtype.val hxy)
    rwa [hA, hA] at ht
  have hu : Function.Surjective f := by
    rintro ⟨_, τ, hτ, rfl⟩
    obtain ⟨D⟩ := hS τ hτ
    let z : O := ⟨D.var Y, τ, hτ, D, rfl⟩
    exact ⟨z, Subtype.ext ((h _ _ (A z) D).mp (hA z))⟩
  letI : Countable O := hc.to_subtype
  have hct : R.Countable := Set.countable_coe_iff.mp hu.countable
  exact ⟨n, v, ⟨hv, F, hF, he⟩, (Nat.card_congr (Equiv.ofBijective f ⟨hi, hu⟩)).trans
    (relDegree_orbit_of_countable hct).2⟩

end
end ZilberPink.Coordinates.ModelConjugation

/-!
## Absolute degree and height tests on arithmetic inputs

The degree factor is the geometric degree times the joint degree
over ℚ of any tuple containing the coefficients of defining
equations. There is no auxiliary field in the test.
-/

namespace ZilberPink.Coordinates.ModelConjugation

open Set RationalAdvance ConjugateCount LinearDegree
noncomputable section

variable {B : ModelObj} {r : ℕ} {V : Variation B.M r}
    {O : Set (Subvariety B.X)} {w : Subvariety B.X → ℕ}

def AbsolutePolynomialBound (B : ModelObj) (O : Set (Subvariety B.X))
    (w : Subvariety B.X → ℕ) : Prop :=
  ∃ a k : ℕ, ∀ Z ∈ O, Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) →
    ∀ (n : ℕ) (v : Vec n), AlgebraicEquations B Z v →
      w Z ≤ a * (1 + relDegree ∅ v * degree B Z)^k

theorem AbsolutePolynomialBound.of_finite (h : O.Finite) : AbsolutePolynomialBound B O w := by
  obtain ⟨a, ha⟩ := (h.image w).bddAbove
  exact ⟨a, 0, fun Z hZ _ _ _ _ => by simpa using ha (mem_image_of_mem _ hZ)⟩

theorem AbsolutePolynomialBound.denominator (h : AbsolutePolynomialBound B O V.intrinsicHeight) :
    AbsolutePolynomialBound B O (lieDenominator V) := by
  obtain ⟨a, k, h⟩ := h
  obtain ⟨C, hC⟩ := lieDenominator_le_intrinsicHeight (B := B) V
  let t := 9 * (r * r)
  refine ⟨C * a^t, k * t, fun Z hZ hD n v hv => ?_⟩
  have he := h Z hZ hD n v hv
  calc
    _ ≤ C * V.intrinsicHeight Z ^ t := hC Z
    _ ≤ C * (a * (1 + relDegree ∅ v * degree B Z)^k)^t := by gcongr
    _ = _ := by rw [mul_pow, ← pow_mul, mul_assoc]

theorem OrbitCriterion.absolute (h : OrbitCriterion V O) (ha : B.M.StableOverAlgebraics)
    (hd : ∀ Z ∈ O, Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X)) :
    O.Finite ↔ AbsolutePolynomialBound B O (lieDenominator V) := by
  refine ⟨AbsolutePolynomialBound.of_finite, ?_⟩
  rintro ⟨a, k, hk⟩
  obtain ⟨S, hS⟩ := h
  obtain ⟨hs, hf, he⟩ := hS S Subset.rfl
  obtain ⟨C, hC⟩ := absolute_degree_retained S
  apply he.mpr
  refine ⟨a * (1 + C)^k, k, fun Z hZ => ?_⟩
  obtain ⟨n, v, hv, ho⟩ := exists_algebraic_orbit_tuple ha S hs Z (hd Z hZ) (hf Z hZ).1.countable
  have hb : relDegree ∅ v * degree B Z ≤ C * totalDegree B S Z := by
    rw [totalDegree, ho, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (hC n v hv.1)
  have hp : 1 + relDegree ∅ v * degree B Z ≤ (1 + C) * (1 + totalDegree B S Z) := by
    rw [add_mul, one_mul, mul_add, mul_one]
    omega
  exact (hk Z hZ (hd Z hZ) n v hv).trans (by rw [mul_assoc, ← mul_pow];gcongr)

theorem DomainInvariant.arithmetic_input_iff_degree (hi : DomainInvariant (B := B) V)
    (ha : B.M.StableOverAlgebraics) (hs : V.ArithmeticSpecials (B := B))
    (Y : Subvariety B.X) (hy : Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X)) :
    (optima V.data.e (inside (Y : Set B.X))).Finite ↔
      AbsolutePolynomialBound B (optima V.data.e (inside (Y : Set B.X))) (lieDenominator V) := by
  apply (hi.optimal_orbits Y.isClosed).absolute ha
  rw [← CodimensionTest.arithmetic_optima ha hs hy]
  exact fun _ h => h.1.2

theorem DomainInvariant.arithmetic_input_iff_height (hi : DomainInvariant (B := B) V)
    (ha : B.M.StableOverAlgebraics) (hs : V.ArithmeticSpecials (B := B))
    (Y : Subvariety B.X) (hy : Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X)) :
    (optima V.data.e (inside (Y : Set B.X))).Finite ↔
      AbsolutePolynomialBound B (optima V.data.e (inside (Y : Set B.X))) V.intrinsicHeight :=
  ⟨AbsolutePolynomialBound.of_finite, fun h =>
    (hi.arithmetic_input_iff_degree ha hs Y hy).mpr h.denominator⟩

theorem DomainInvariant.finiteOptima_iff_absolute (hi : DomainInvariant (B := B) V)
    (ha : B.M.StableOverAlgebraics) (hs : V.ArithmeticSpecials (B := B)) :
    V.FiniteOptima ↔ ∀ Y : Subvariety B.X, Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) →
      AbsolutePolynomialBound B (optima V.data.e (inside (Y : Set B.X))) (lieDenominator V) := by
  refine ⟨fun h Y _ => AbsolutePolynomialBound.of_finite (h _ Y.isClosed), fun h => ?_⟩
  apply (hs.finiteOptima_iff_arithmetic_drops ha).mpr
  intro Y hY
  exact (Variation.boundsDrops_of_finite ((hi.arithmetic_input_iff_degree ha hs Y hY).mpr (h Y hY))).arithmetic

end
end ZilberPink.Coordinates.ModelConjugation
