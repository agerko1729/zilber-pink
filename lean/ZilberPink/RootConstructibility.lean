import ZilberPink.RootElimination

/-!
# Excluding a polynomial zero in a finite fiber

Compare two counts of roots, with multiplicity, before and
after adding the extra equation. A strict increase in the
number failing some equation detects the desired root.
-/

namespace ZilberPink.RootElimination

open Filter Set ComplexGerms
open scoped Topology

variable {I : Type*}

private theorem count_lt_iff {α : Type*} (s : Multiset α) (u v : α → Prop)
    [DecidablePred u] [DecidablePred v] (h : ∀ z, u z → v z) :
    s.countP u < s.countP v ↔ ∃ z ∈ s, v z ∧ ¬ u z := by
  have he : s.countP (fun z => v z ∧ u z) = s.countP u :=
    Multiset.countP_congr rfl fun z _ => propext ⟨And.right, fun hu => ⟨h z hu, hu⟩⟩
  rw [Multiset.countP_eq_countP_filter_add s v u, Multiset.countP_filter,
    Multiset.countP_filter, he, ← Multiset.countP_pos]
  omega

/-- Adding an equation increases the failure count exactly
when it does not vanish on the entire common root set. -/
theorem common_ne_iff {p : Polynomial ℂ} (hp : p.Monic)
    (q : I → Polynomial ℂ) (q' : Polynomial ℂ) :
    (∃ z, p.eval z = 0 ∧ (∀ i, (q i).eval z = 0) ∧ q'.eval z ≠ 0) ↔
      badCount p q < badCount p (fun i : Option I => i.elim q' q) := by
  classical
  let u := fun z => ∃ i, (q i).eval z ≠ 0
  let v := fun z => ∃ i : Option I, (i.elim q' q).eval z ≠ 0
  have h : ∀ z, u z → v z := fun _ ⟨i, hi⟩ => ⟨some i, hi⟩
  change _ ↔ p.roots.countP u < p.roots.countP v
  rw [count_lt_iff p.roots u v h]
  constructor
  · rintro ⟨z, hpz, hq, hn⟩
    exact ⟨z, (Polynomial.mem_roots hp.ne_zero).mpr hpz, ⟨none, hn⟩,
      fun ⟨i, hi⟩ => hi (hq i)⟩
  · rintro ⟨z, hz, ⟨_ | i, hi⟩, hn⟩
    · exact ⟨z, (Polynomial.mem_roots hp.ne_zero).mp hz, fun i => not_ne_iff.mp
        (fun hq => hn ⟨i, hq⟩), hi⟩
    · exact (hn ⟨i, hi⟩).elim

variable [Finite I] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {m n : ℕ} {p q' : E → Polynomial ℂ} {q : I → E → Polynomial ℂ}

/-- Existence of a common root avoiding a specified polynomial
zero set is locally a finite Boolean combination of equations. -/
theorem constructible_tests (hp : ∀ᶠ y in 𝓝 x, (p y).Monic ∧ (p y).natDegree = m)
    (hq : ∀ i, ∀ᶠ y in 𝓝 x, (q i y).natDegree ≤ n)
    (hq' : ∀ᶠ y in 𝓝 x, (q' y).natDegree ≤ n)
    (hap : ∀ k, AnalyticAt ℂ (fun y => (p y).coeff k) x)
    (haq : ∀ i k, AnalyticAt ℂ (fun y => (q i y).coeff k) x)
    (haq' : ∀ k, AnalyticAt ℂ (fun y => (q' y).coeff k) x) :
    ConstructibleAt
      {y | ∃ z, (p y).eval z = 0 ∧ (∀ i, (q i y).eval z = 0) ∧ (q' y).eval z ≠ 0} x := by
  let Q := fun (i : Option I) y => i.elim (q' y) (fun j => q j y)
  have hd : ∀ i, ∀ᶠ y in 𝓝 x, (Q i y).natDegree ≤ n := by
    rintro (_ | i)
    · exact hq'
    · exact hq i
  have ha : ∀ i k, AnalyticAt ℂ (fun y => (Q i y).coeff k) x := by
    rintro (_ | i)
    · exact haq'
    · exact haq i
  let u := fun y => badCount (p y) (fun i => q i y)
  let v := fun y => badCount (p y) (fun i => Q i y)
  let S := fun k : Fin (m + 1) => {y | u y < k.val} ∩ {y | v y < k.val}ᶜ
  have hs : ∀ k, ConstructibleAt (S k) x := fun k =>
    (analytic_count_tests hp hq hap haq k.val).constructible.inter
      (analytic_count_tests hp hd hap ha k.val).constructible.compl
  refine (ConstructibleAt.iUnion hs).congr ?_
  filter_upwards [hp] with y hy
  rw [common_ne_iff hy.1]
  change y ∈ ⋃ k, S k ↔ u y < v y
  constructor
  · intro h
    obtain ⟨k, hk, hn⟩ := mem_iUnion.mp h
    exact lt_of_lt_of_le hk (le_of_not_gt hn)
  · intro h
    have hv : v y ≤ m := (badCount_le _ _).trans_eq hy.2
    exact mem_iUnion.mpr ⟨⟨v y, Nat.lt_succ_of_le hv⟩, h, lt_irrefl (v y)⟩

end ZilberPink.RootElimination
