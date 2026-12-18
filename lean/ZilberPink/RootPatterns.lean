import ZilberPink.AnalyticRootTuples
import ZilberPink.GenericFilter
import ZilberPink.RootElimination

/-!
# Generic constancy of equations on enumerated roots

The number of roots on which a test polynomial vanishes, with
multiplicity, is generically locally constant. Nonvanishing
persists by continuity. Equality of the counts then gives
persistence for the zeros as well, on any nearby enumeration.
-/

namespace ZilberPink.RootElimination

open Filter ComplexGerms
open scoped Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {p q : E → Polynomial ℂ} {m n : ℕ}

theorem eventually_analytic_coeff (hq : ∀ᶠ y in 𝓝 x, (q y).natDegree ≤ n)
    (haq : ∀ j, AnalyticAt ℂ (fun y => (q y).coeff j) x) :
    ∀ᶠ y in 𝓝 x, ∀ j, AnalyticAt ℂ (fun t => (q t).coeff j) y := by
  have ha : ∀ᶠ y in 𝓝 x, ∀ k : Fin (n + 1), AnalyticAt ℂ (fun t => (q t).coeff k.val) y :=
    eventually_all.mpr fun k => (haq k.val).eventually_analyticAt
  filter_upwards [ha, eventually_eventually_nhds.mpr hq] with y hy hd j
  by_cases hj : j ≤ n
  · exact hy ⟨j, Nat.lt_succ_of_le hj⟩
  apply (analyticAt_const (v := (0 : ℂ))).congr
  exact hd.mono fun _ h => (Polynomial.coeff_eq_zero_of_natDegree_lt (h.trans_lt (lt_of_not_ge hj))).symm

theorem generic_count {I : Type*} [Finite I] {q : I → E → Polynomial ℂ}
    (hp : ∀ᶠ y in 𝓝 x, (p y).Monic ∧ (p y).natDegree = m)
    (hq : ∀ i, ∀ᶠ y in 𝓝 x, (q i y).natDegree ≤ n)
    (hap : ∀ j, AnalyticAt ℂ (fun y => (p y).coeff j) x)
    (haq : ∀ i j, AnalyticAt ℂ (fun y => (q i y).coeff j) x) :
    ∃ k : ℕ, ∀ᶠ y in generic x, badCount (p y) (fun i => q i y) = k := by
  let f := fun y => badCount (p y) (fun i => q i y)
  have hs (k : ℕ) : ConstructibleAt {y | f y = k} x := by
    apply ((analytic_count_tests hp hq hap haq (k + 1)).constructible.inter
      (analytic_count_tests hp hq hap haq k).constructible.compl).congr
    exact Eventually.of_forall fun y => by change f y < k + 1 ∧ ¬ f y < k ↔ f y = k; omega
  by_contra hn
  have he (k : Fin (m + 1)) : ∀ᶠ y in generic x, f y ≠ k.val :=
    (hs k.val).generic_dichotomy.resolve_left (fun hh => hn ⟨k.val, hh⟩)
  obtain ⟨y, hy, hd⟩ := ((eventually_all.mpr he).and (hp.filter_mono generic_le_nhds)).exists
  have hle : f y ≤ m := (badCount_le _ _).trans_eq hd.2
  exact hy ⟨f y, Nat.lt_succ_of_le hle⟩ rfl

private theorem count_tuple (p q : Polynomial ℂ) {b : Fin m → ℂ}
    (hb : Finset.univ.val.map b = p.roots) :
    badCount p (fun _ : Unit => q) =
      (Finset.univ.filter fun i => q.eval (b i) ≠ 0).card := by
  classical
  rw [badCount, ← hb, Multiset.countP_map]
  simp only [exists_const]
  rfl

/-- The predicate at every root in any enumeration persists
in a neighborhood of the tuple, for generic base points. -/
theorem generic_pattern (hp : ∀ᶠ y in 𝓝 x, (p y).Monic ∧ (p y).natDegree = m)
    (hq : ∀ᶠ y in 𝓝 x, (q y).natDegree ≤ n)
    (hap : ∀ j, AnalyticAt ℂ (fun y => (p y).coeff j) x)
    (haq : ∀ j, AnalyticAt ℂ (fun y => (q y).coeff j) x) :
    ∀ᶠ y in generic x, ∀ b : Fin m → ℂ, Finset.univ.val.map b = (p y).roots →
      ∀ᶠ t in 𝓝 (y, b), Finset.univ.val.map t.2 = (p t.1).roots →
        ∀ j, (q t.1).eval (t.2 j) = 0 ↔ (q y).eval (b j) = 0 := by
  classical
  obtain ⟨k, hk⟩ := generic_count (q := fun _ : Unit => q) hp (fun _ => hq) hap (fun _ => haq)
  filter_upwards [eventually_nhds_of_generic hk,
    (eventually_eventually_nhds.mpr hq).filter_mono generic_le_nhds,
    (eventually_analytic_coeff hq haq).filter_mono generic_le_nhds] with y hk' hdy hay b hb
  let S := fun (t : E × (Fin m → ℂ)) => Finset.univ.filter fun j => (q t.1).eval (t.2 j) ≠ 0
  have he : ∀ᶠ t in 𝓝 (y, b), S (y, b) ⊆ S t := by
    apply (eventually_all_finset _).mpr
    intro j hj
    have hc' : ContinuousAt (fun t : E × (Fin m → ℂ) => (t.1, t.2 j)) (y, b) := by fun_prop
    have hc : ContinuousAt (fun t : E × (Fin m → ℂ) => (q t.1).eval (t.2 j)) (y, b) :=
      (analytic_eval hdy hay (b j)).continuousAt.comp_of_eq hc' rfl
    exact (hc.eventually_ne (Finset.mem_filter.mp hj).2).mono fun _ ht =>
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩
  filter_upwards [he, continuous_fst.continuousAt.eventually hk'] with t ht hk'' htu j
  have hcard : (S t).card = (S (y, b)).card :=
    (count_tuple _ _ htu).symm.trans (hk''.trans (hk'.self_of_nhds.symm.trans (count_tuple _ _ hb)))
  have hs := Finset.eq_of_subset_of_card_le ht hcard.le
  have hj : j ∉ S t ↔ j ∉ S (y, b) := by rw [hs]
  simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hj

end ZilberPink.RootElimination
