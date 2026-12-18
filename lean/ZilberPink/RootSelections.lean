import ZilberPink.RootConstructibility

/-!
# Existence of a root satisfying a Boolean combination of tests

For each allowed pattern, multiply the polynomials required
to be nonzero and apply elimination with one inequation.
-/

namespace ZilberPink.RootElimination

open Filter Set ComplexGerms
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {I : Type*} {x : E} {m n : ℕ} {p : E → Polynomial ℂ} {q : I → E → Polynomial ℂ}

private theorem analytic_prod_coeff (ha : ∀ i k, AnalyticAt ℂ (fun y => (q i y).coeff k) x)
    (s : Finset I) : ∀ k, AnalyticAt ℂ (fun y => (∏ i ∈ s, q i y).coeff k) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro k
    simp only [Finset.prod_empty]
    exact analyticAt_const
  | insert i s hi ih =>
    intro k
    simp only [Finset.prod_insert hi, Polynomial.coeff_mul]
    exact Finset.analyticAt_fun_sum _ fun t _ => (ha i t.1).fun_mul (ih t.2)

variable [Finite I]
    (hp : ∀ᶠ y in 𝓝 x, (p y).Monic ∧ (p y).natDegree = m)
    (hq : ∀ i, ∀ᶠ y in 𝓝 x, (q i y).natDegree ≤ n)
    (hap : ∀ k, AnalyticAt ℂ (fun y => (p y).coeff k) x)
    (haq : ∀ i k, AnalyticAt ℂ (fun y => (q i y).coeff k) x)

include hp hq hap haq

private theorem constructible_pattern (S : Set I) :
    ConstructibleAt {y | ∃ z, (p y).eval z = 0 ∧ {i | (q i y).eval z = 0} = S} x := by
  classical
  let s := Sᶜ.toFinite.toFinset
  let u := fun y => ∏ i ∈ s, q i y
  let N := max n (∑ i ∈ s, n)
  have hd : ∀ᶠ y in 𝓝 x, (u y).natDegree ≤ N := by
    filter_upwards [eventually_all.mpr hq] with y hy
    apply (Polynomial.natDegree_prod_le _ _).trans
    exact (Finset.sum_le_sum fun i _ => hy i).trans (le_max_right _ _)
  have ht := constructible_tests (q := fun i : S => q i.val) hp
    (fun i => (hq i.val).mono fun _ h => h.trans (le_max_left _ _)) hd hap
    (fun i => haq i.val) (analytic_prod_coeff haq s)
  apply ht.congr
  refine Eventually.of_forall fun y => ?_
  have he (z : ℂ) : (u y).eval z ≠ 0 ↔ ∀ i ∉ S, (q i y).eval z ≠ 0 := by
    change (Polynomial.evalRingHom z) (∏ i ∈ s, q i y) ≠ 0 ↔ _
    rw [map_prod, Finset.prod_ne_zero_iff]
    simp only [s, Set.Finite.mem_toFinset, mem_compl_iff, Polynomial.coe_evalRingHom]
  constructor
  · rintro ⟨z, hz, h, hn⟩
    refine ⟨z, hz, Set.ext fun i => ?_⟩
    exact ⟨fun hi => by_contra fun h' => (he z).mp hn i h' hi, fun hi => h ⟨i, hi⟩⟩
  · rintro ⟨z, hz, h⟩
    refine ⟨z, hz, fun i => ?_, (he z).mpr ?_⟩
    · exact (Set.ext_iff.mp h i.val).mpr i.property
    · exact fun i hi h' => hi ((Set.ext_iff.mp h i).mp h')

/-- Existence of a root realizing any of the allowed vanishing
patterns is constructible as a germ. -/
theorem constructible_exists_root (Q : Set I → Prop) :
    ConstructibleAt {y | ∃ z, (p y).eval z = 0 ∧ Q {i | (q i y).eval z = 0}} x := by
  have h := ConstructibleAt.iUnion (fun S : {S // Q S} => constructible_pattern hp hq hap haq S.val)
  apply h.congr
  refine Eventually.of_forall fun y => ?_
  constructor
  · intro hy
    obtain ⟨S, z, hz, he⟩ := mem_iUnion.mp hy
    exact ⟨z, hz, he.symm ▸ S.property⟩
  · rintro ⟨z, hz, hQ⟩
    exact mem_iUnion.mpr ⟨⟨_, hQ⟩, z, hz, rfl⟩

end ZilberPink.RootElimination
