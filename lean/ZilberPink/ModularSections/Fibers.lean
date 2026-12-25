import ZilberPink.ModularSections.Heights

/-!
# Bounded height on invariant constructible sets

An infinite coordinate projection contains all but finitely many
natural numbers. Each can be lifted to an algebraic solution by
specialization. Northcott's theorem rules this out at bounded height.
-/

namespace ZilberPink.AffineTest

open Set Coordinates ConjugateCount
open private Test.finite_tests from ZilberPink.RiemannArithmeticSpecialize
open private ConjugateCount.finite_fixed_height from ZilberPink.CompactCounts.OrbitSpan
noncomputable section

variable {k : ℕ} {S : Set (Vec k)}

private theorem Test.coordinate (h : Test S) (i : Fin k) :
    ((fun x => x i) '' S).Finite ∨ ((fun x => x i) '' S)ᶜ.Finite := by
  let A := (fun x => x i) '' S
  let B := (fun x : Vec k => x ∘ (fun _ : Unit => i)) '' S
  let T := (fun x : Unit ⊕ Unit → ℂ => x ∘ Sum.inr) ⁻¹' B
  have hT : Test T := (h.project (fun _ : Unit => i)).preimage (fun _ => Expression.proj _)
  let f (t : ℂ) : Unit ⊕ Unit → ℂ := Sum.elim (fun _ => 0) (fun _ => t)
  have he (t) : f t ∈ T ↔ t ∈ A :=
    ⟨fun ⟨x, hx, ht⟩ => ⟨x, hx, congrFun ht ()⟩, fun ⟨x, hx, ht⟩ => ⟨x, hx, funext fun _ => ht⟩⟩
  obtain ⟨P, hP⟩ := Test.finite_tests hT
  obtain ⟨_, hl⟩ := line_zeros P
  obtain ⟨E, _, hE⟩ := hl (fun _ => 0)
  by_cases hn : A ⊆ (E : Set ℂ)
  · exact .inl (E.finite_toSet.subset hn)
  obtain ⟨x, hx, hxe⟩ := not_subset.mp hn
  refine .inr (E.finite_toSet.subset fun y hy => ?_)
  by_contra hye
  exact hy ((he y).mp (hP (f x) ((he x).mpr hx) (f y) (fun p hp => hE p hp x hxe y hye)))

theorem Test.finite_of_bounded_height (h : Test S)
    (hs : ∀ σ : ArithmeticAut, ∀ x ∈ S, σ ∘ x ∈ S) {H : ℝ}
    (hb : ∀ x ∈ S, (∀ i, IsAlgebraic ℚ (x i)) → coordinateHeights x H) :
    S.Finite ∧ ∀ x ∈ S, ∀ i, IsAlgebraic ℚ (x i) := by
  obtain ⟨m, hm⟩ := exists_nat_ge (H / Real.log 2)
  have hh : H ≤ (m:ℝ)*Real.log 2 := (div_le_iff₀ (by positivity)).mp hm
  have hf (i : Fin k) : ((fun x => x i) '' S).Finite := by
    rcases h.coordinate i with he|he
    · exact he
    exfalso
    apply infinite_range_of_injective (Nat.cast_injective : Function.Injective (fun n : ℕ => (n : ℂ)))
    refine (he.union (ConjugateCount.finite_fixed_height ∅ m)).subset ?_
    rintro _ ⟨n, rfl⟩
    by_cases hn : (n:ℂ) ∈ (fun x => x i) '' S
    swap
    · exact .inl hn
    right
    obtain ⟨x, hx, hn⟩ := hn
    let T := S ∩ {u : Vec k | u i = (n:ℂ)}
    have hT : Test T := h.inter (Test.eq (Expression.proj i) (Expression.const n))
    have hst (σ : ArithmeticAut) (u : Vec k) (hu : u ∈ T) : σ ∘ u ∈ T :=
      ⟨hs σ u hu.1, (congrArg σ hu.2).trans (map_natCast σ n)⟩
    obtain ⟨y, hy, _⟩ := hT.exists_algebraic_path hst ⟨x, hx, hn⟩
    have h' := hb y.val y.property.1 hy i
    rw [show y.val i = (n:ℂ) from y.property.2] at h'
    exact ⟨fun _ => ⟨h'.1, h'.2.mono hh⟩, fun σ _ => map_natCast σ n⟩
  refine ⟨(Set.Finite.pi' hf).subset (fun _ hx i => mem_image_of_mem _ hx), fun x hx i => ?_⟩
  apply algebraic_of_finite_orbit
  exact (hf i).subset (by rintro _ ⟨σ, rfl⟩; exact ⟨σ ∘ x, hs σ x hx, rfl⟩)

end
end ZilberPink.AffineTest

/-!
## Constructibility of the weighted modular equations

The pivot values can be parameters. Only the determinants must
be fixed when writing the equations.
-/

namespace ZilberPink.Legendre.PowerSections.Recurrence

open Set Coordinates AffineTest MvPolynomial ConjugateCount
noncomputable section

variable {k d : ℕ} (R : Recurrence k d)

theorem fits_test : Test {u | R.Fits u} := by
  unfold Fits
  apply Test.for_some
  apply Test.inter
  · apply Test.forall'
    intro i
    refine Test.eq (Expression.proj (.inl i : Fin k ⊕ Fin k)) ?_
    exact ⟨X (Sum.inr i) ^ R.exp i, by simp⟩
  apply Test.forall'
  intro i
  refine Test.eq (Expression.proj (.inr i : Fin k ⊕ Fin k)) ?_
  exact ⟨∑ a, C (R.coeff i a : ℂ) * X (Sum.inr (R.pivot a)), by simp⟩

private theorem hecke_test {I : Type} (i j : I) {N : ℕ} (hn : 0 < N) :
    Test {x : I → ℂ | CM.Correspondence N (x i) (x j)} := by
  obtain ⟨P, hP⟩ := CM.exists_correspondence_equation hn
  let Q := P.eval₂ (Polynomial.eval₂RingHom (C : ℂ →+* Poly I) (X i)) (X j)
  have he (v : I → ℂ) : eval v Q = AtInfinity.value P (v j) (v i) := by
    have hh : (eval v).comp (Polynomial.eval₂RingHom (C : ℂ →+* Poly I) (X i)) =
        Polynomial.evalRingHom (v i) := by ext <;> simp
    unfold Q AtInfinity.value
    rw [Polynomial.hom_eval₂, hh, eval_X]
  simpa only [he, ←hP] using Test.zero Q

theorem fixed_test {I : Type} (j : Fin k → I) (b : (I → ℂ) → Vec d)
    (hb : ∀ a, Expression (fun x => b x a)) (N : Fin d → ℕ) :
    Test {x | R.Fixed (b x) N (x ∘ j)} := by
  unfold Fixed
  apply Test.forall'
  intro a
  cases R.partner a with
  | none => exact Test.eq (Expression.proj _) (hb a)
  | some i =>
    change Test {x : I → ℂ | 0 < N a ∧ CM.Correspondence (N a) (x (j (R.pivot a))) (x (j i))}
    by_cases hn : 0 < N a
    · simpa only [hn, true_and] using hecke_test (j (R.pivot a)) (j i) hn
    simpa only [hn, false_and, one_ne_zero] using Test.eq (Expression.const (I := I) 1) (Expression.const 0)

theorem fits_map (σ : ArithmeticAut) {u : Vec k} (hu : R.Fits u) : R.Fits (σ ∘ u) := by
  obtain ⟨z, hz, he⟩ := hu
  refine ⟨σ ∘ z, fun i => ?_, fun i => ?_⟩
  · simp only [Function.comp_apply, hz, map_pow]
  simpa only [Function.comp_apply, map_sum, map_mul, map_ratCast] using congrArg σ (he i)

theorem fixed_map (σ : ArithmeticAut) {u : Vec k} {N : Fin d → ℕ} {b : Vec d}
    (hu : R.Fixed b N u) : R.Fixed (σ ∘ b) N (σ ∘ u) := by
  intro i
  have h := hu i
  cases he : R.partner i with
  | none => rw [he] at h; exact congrArg σ h
  | some j => rw [he] at h; exact ⟨h.1, h.2.map h.1 σ.toRingEquiv⟩

end
end ZilberPink.Legendre.PowerSections.Recurrence

/-!
## Finiteness for prescribed modular determinants

A height bound on algebraic solutions gives finiteness of the
whole complex fiber over algebraic parameters. Constructibility
then extends finiteness to complex parameters.
-/

namespace ZilberPink.Legendre.PowerSections.Recurrence

open Set Coordinates ConjugateCount AffineTest
noncomputable section

variable {k d : ℕ} (R : Recurrence k d)

theorem finite_of_height {b : Vec d} (hb : ∀ i, IsAlgebraic ℚ (b i)) {N : Fin d → ℕ}
    (h : ∃ C : ℝ, ∀ (u : Vec k), R.Fits u → R.Fixed b N u →
      (∀ i, IsAlgebraic ℚ (u i)) → coordinateHeights u C) :
    {u | R.Fits u ∧ R.Fixed b N u}.Finite ∧
      ∀ u, R.Fits u → R.Fixed b N u → ∀ i, IsAlgebraic ℚ (u i) := by
  obtain ⟨C, hC⟩ := h
  let S := {u | R.Fits u ∧ R.Fixed b N u}
  have hs : Test S := R.fits_test.inter (R.fixed_test id (fun _ => b) (fun a => Expression.const (b a)) N)
  have ha (σ : ArithmeticAut) (u) (hu : u ∈ S) : σ ∘ u ∈ S := by
    have he : σ ∘ b = b := funext fun i => σ.fix (hb i)
    have ht := R.fixed_map σ hu.2
    rw [he] at ht
    exact ⟨R.fits_map σ hu.1, ht⟩
  obtain ⟨hf, hu⟩ := hs.finite_of_bounded_height ha (fun u ht => hC u ht.1 ht.2)
  exact ⟨hf, fun u h₁ h₂ => hu u ⟨h₁, h₂⟩⟩

theorem finite_all {N : Fin d → ℕ}
    (h : ∀ b : Vec d, (∀ i, IsAlgebraic ℚ (b i)) → {u | R.Fits u ∧ R.Fixed b N u}.Finite)
    (b : Vec d) : {u | R.Fits u ∧ R.Fixed b N u}.Finite := by
  let S := fun b => {u | R.Fits u ∧ R.Fixed b N u}
  let T := {x : Fin d ⊕ Fin k → ℂ | x ∘ Sum.inr ∈ S (x ∘ Sum.inl)}
  have hT : Test T :=
    (R.fits_test.preimage (fun i => Expression.proj (Sum.inr i))).inter
      (R.fixed_test Sum.inr (fun x => x ∘ Sum.inl) (fun i => Expression.proj (Sum.inl i)) N)
  have ha (σ : ArithmeticAut) (x) (hx : x ∈ T) : σ ∘ x ∈ T :=
    ⟨R.fits_map σ hx.1, R.fixed_map σ hx.2⟩
  have hf (i : Fin k) : ((fun u => u i) '' S b).Finite := by
    let j : Fin d ⊕ Unit → Fin d ⊕ Fin k := Sum.elim Sum.inl (fun _ => Sum.inr i)
    let A := (fun x => x ∘ j) '' T
    have he (v : Vec d) : lineFiber A v = (fun u => u i) '' S v := by
      ext z
      constructor
      · rintro ⟨x, hx, hex⟩
        have hv : x ∘ Sum.inl = v := funext fun a => congrFun hex (.inl a)
        exact ⟨x ∘ Sum.inr, hv ▸ hx, congrFun hex (.inr ())⟩
      rintro ⟨u, hu, rfl⟩
      exact ⟨Sum.elim v u, hu, funext (fun a => by cases a <;> rfl)⟩
    have hA (σ : ArithmeticAut) (x) (hx : x ∈ A) : σ ∘ x ∈ A := by
      obtain ⟨y, hy, rfl⟩ := hx
      exact ⟨σ ∘ y, ha σ y hy, rfl⟩
    obtain ⟨_, hh⟩ := (hT.project j).uniform_line_fibers hA (fun v hv => by
      rw [he]
      exact ((h v hv).image _).countable)
    rw [←he]
    exact (hh b).1
  exact (Set.Finite.pi' hf).subset (fun _ hu i => mem_image_of_mem _ hu)

end
end ZilberPink.Legendre.PowerSections.Recurrence

/-!
## Optimal points isolated by weighted modular coordinates

Fixing the determinants and singular moduli first gives algebraicity of
the projected coordinates. Their heights then satisfy the growth bound
for isolated fibers even when the other coordinates are transcendental.
-/

namespace ZilberPink.Legendre.PowerSections.Recurrence
open Set Coordinates RankSections ConjugateCount HeckeExcess AffineLine TriangleCusp
open private HeckeExcess.regular_invariant from ZilberPink.ModularOrbits.Fibers
open private HeckeExcess.invariant_degree from ZilberPink.ModularIndices.Heights
noncomputable section

variable {m k d : ℕ} (R : Recurrence m d)

theorem finite_fixed (b : Vec d) (N : Fin d → ℕ) :
    {u | R.Fits u ∧ R.Fixed b N u}.Finite :=
  R.finite_all (fun _ hb => (R.finite_of_height hb (R.fixed_height hb N)).1) b

theorem flex_algebraic {u : Vec m} (hf : R.Fits u) (hu : R.Flex u) :
    ∀ i, IsAlgebraic ℚ (u i) := by
  have h (a : Fin d) : ∃ (b : ℂ) (N : ℕ), IsAlgebraic ℚ b ∧
      (R.partner a).elim (u (R.pivot a) = b)
        (fun j => 0 < N ∧ CM.Correspondence N (u (R.pivot a)) (u j)) := by
    have hh := hu a
    cases he : R.partner a with
    | none =>
      rw [he, Andre.singular_eq] at hh
      obtain ⟨y, hy, hxy⟩ := hh
      exact ⟨jInvariant y, 0, IsogenyHeight.invariant_algebraic (exceptional_algebraic hy), hxy.symm⟩
    | some j =>
      rw [he] at hh
      obtain ⟨N, hN, hc⟩ := hh
      exact ⟨0, N, isAlgebraic_zero, hN, hc⟩
  choose b N hb hn using h
  exact (R.finite_of_height hb (R.fixed_height hb N)).2 u hf hn

theorem finite_projection (p : Fin m → Fin k) (Y : Subvariety (power k).X) :
    {x | x ∈ optimalPoints (joint k).V Y ∧ IsolatedFiber (fun y => Invariants y ∘ p) Y x ∧
      R.Fits (Invariants x ∘ p) ∧ R.Flex (Invariants x ∘ p)}.Finite := by
  obtain ⟨C, hC, h⟩ := R.flex_height _ (Orbit.growthExponent_pos k)
  refine (finite_optimal_isolated_growth_complex Y (g := fun y => Invariants y ∘ p)
    (fun i => HeckeExcess.regular_invariant (p i)) C).subset ?_
  rintro x ⟨hx, hi, hf, hu⟩
  have ha := R.flex_algebraic hf hu
  have hh := h _ hf hu ha
  have hd : Orbit.maxDegree (Invariants x ∘ p) ≤ Orbit.maxDegree (parameters x) := by
    apply Finset.sup_le
    intro i _
    have hj : IsAlgebraic ℚ (jInvariant (parameters x (p i))) := ha i
    have ht := ModularDescent.algebraic_preimage (coord_notMem _) (fun σ => σ.fix hj)
    exact (HeckeExcess.invariant_degree ht).trans
      (Finset.le_sup (f := fun j => (minpoly ℚ (parameters x j)).natDegree) (Finset.mem_univ _))
  refine ⟨hx, hi, fun i => ⟨(hh i).1, (hh i).2.mono ?_⟩⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
    (add_le_add_right (Nat.cast_le.mpr hd) _) (Orbit.growthExponent_pos k).le) hC

end
end ZilberPink.Legendre.PowerSections.Recurrence
