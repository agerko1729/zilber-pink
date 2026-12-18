import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Analytic.Constructions

/-!
# Neighborhoods of enumerated polynomial roots

Near a monic polynomial of fixed degree, all enumerations of
the roots with multiplicity stay in a compact set. The
factorization identity determines the limiting tuples.
-/

namespace ZilberPink.RootElimination

open Set Filter
open scoped Topology NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {x : E} {p : E → Polynomial ℂ} {m : ℕ}

theorem analytic_eval (h : ∀ᶠ y in 𝓝 x, (p y).natDegree ≤ m)
    (ha : ∀ j, AnalyticAt ℂ (fun y => (p y).coeff j) x) (z : ℂ) :
    AnalyticAt ℂ (fun t : E × ℂ => (p t.1).eval t.2) (x, z) := by
  have hf : AnalyticAt ℂ
      (fun t : E × ℂ => ∑ j ∈ Finset.range (m + 1), (p t.1).coeff j * t.2 ^ j) (x, z) :=
    Finset.analyticAt_fun_sum _ fun j _ =>
      ((ha j).comp_of_eq analyticAt_fst rfl).fun_mul (analyticAt_snd.fun_pow _)
  refine hf.congr ?_
  filter_upwards [continuous_fst.continuousAt.eventually h] with t ht
  exact (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le ht) _).symm

private theorem exists_tuple (s : Multiset ℂ) {m : ℕ} (h : s.card = m) :
    ∃ b : Fin m → ℂ, Finset.univ.val.map b = s := by
  induction s using Quot.inductionOn with
  | _ L =>
    change L.length = m at h
    subst m
    exact ⟨L.get, by rw [Fin.univ_val_map, List.ofFn_get]; rfl⟩

private theorem tuple_iff {p : Polynomial ℂ} (hp : p.Monic) (b : Fin m → ℂ) :
    Finset.univ.val.map b = p.roots ↔ ∀ w : ℂ, ∏ i, (w - b i) = p.eval w := by
  let T := Finset.univ.val.map b
  let f := (T.map fun z => Polynomial.X - Polynomial.C z).prod
  have he (w : ℂ) : f.eval w = ∏ i, (w - b i) := by
    change (Polynomial.evalRingHom w) _ = _
    rw [map_multiset_prod, Multiset.map_map, show T = Finset.univ.val.map b from rfl, Multiset.map_map]
    simp only [Function.comp_def, Polynomial.coe_evalRingHom, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C]
    rfl
  constructor
  · intro h w
    have hf : f = p := by
      unfold f T
      rw [h]
      exact Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hp
        (IsAlgClosed.splits p).natDegree_eq_card_roots.symm
    rw [← he, hf]
  · intro h
    have hf : f = p := Polynomial.funext fun w => (he w).trans (h w)
    rw [← hf]
    exact (Polynomial.roots_multiset_prod_X_sub_C T).symm

private theorem tuples_compact (hp : ∀ᶠ y in 𝓝 x, (p y).Monic ∧ (p y).natDegree = m)
    (ha : ∀ j, AnalyticAt ℂ (fun y => (p y).coeff j) x) :
    ∃ K : Set (Fin m → ℂ), IsCompact K ∧
      ∀ᶠ y in 𝓝 x, ∃ b ∈ K, Finset.univ.val.map b = (p y).roots := by
  let a := fun y i => ‖(p y).coeff i‖₊
  let C := (Finset.range m).sup (a x) + 1
  have h : ∀ᶠ y in 𝓝 x, ∀ i ∈ Finset.range m, a y i < C := by
    apply (eventually_all_finset _).mpr
    intro i hi
    have hx : a x i < C := lt_of_le_of_lt (Finset.le_sup hi) (lt_add_one _)
    exact (ha i).continuousAt.nnnorm.eventually_lt continuousAt_const hx
  let D := Metric.closedBall (0 : ℂ) ((C + 1 : ℝ≥0) : ℝ)
  refine ⟨univ.pi fun _ => D, isCompact_univ_pi fun _ => isCompact_closedBall _ _, ?_⟩
  filter_upwards [h, hp] with y hy hm
  obtain ⟨b, hb⟩ := exists_tuple (p y).roots ((IsAlgClosed.splits _).natDegree_eq_card_roots.symm.trans hm.2)
  refine ⟨b, ?_, hb⟩
  intro i _
  have hr : (p y).IsRoot (b i) := (Polynomial.mem_roots hm.1.ne_zero).mp (by rw [← hb]; simp)
  have hu : (p y).cauchyBound ≤ C + 1 := by
    rw [Polynomial.cauchyBound, hm.2, hm.1.leadingCoeff, nnnorm_one, div_one]
    exact add_le_add_left (Finset.sup_le fun j hj => (hy j hj).le) 1
  change b i ∈ D
  unfold D
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (hr.norm_lt_cauchyBound hm.1.ne_zero).le.trans hu

/-- To verify a local property, it suffices to work near each
central enumeration and restrict to exact root tuples. -/
theorem eventually_of_tuples (hp : ∀ᶠ y in 𝓝 x, (p y).Monic ∧ (p y).natDegree = m)
    (ha : ∀ j, AnalyticAt ℂ (fun y => (p y).coeff j) x) {P : E → Prop}
    (h : ∀ b : Fin m → ℂ, Finset.univ.val.map b = (p x).roots →
      ∀ᶠ t in 𝓝 (x, b), Finset.univ.val.map t.2 = (p t.1).roots → P t.1) :
    ∀ᶠ y in 𝓝 x, P y := by
  obtain ⟨K, hK, hb⟩ := tuples_compact hp ha
  have h' : ∀ᶠ y in 𝓝 x, ∀ b ∈ K, Finset.univ.val.map b = (p y).roots → P y := by
    apply hK.eventually_forall_of_forall_eventually
    intro b _
    by_cases he : Finset.univ.val.map b = (p x).roots
    · exact h b he
    rw [tuple_iff hp.self_of_nhds.1] at he
    push Not at he
    obtain ⟨w, hw⟩ := he
    have hf : ContinuousAt (fun t : E × (Fin m → ℂ) => (p t.1).eval w) (x, b) :=
      (analytic_eval (hp.mono fun _ h => h.2.le) ha w).continuousAt.comp_of_eq
        (continuous_fst.prodMk continuous_const).continuousAt rfl
    have hg : Continuous (fun t : E × (Fin m → ℂ) => ∏ i, (w - t.2 i)) := by fun_prop
    have hn := (hg.continuousAt.sub hf).eventually_ne (sub_ne_zero.mpr hw)
    filter_upwards [hn, continuous_fst.continuousAt.eventually hp] with t ht hm htu
    exact (ht (sub_eq_zero.mpr ((tuple_iff hm.1 t.2).mp htu w))).elim
  filter_upwards [h', hb] with y hy ht
  obtain ⟨b, hbk, heb⟩ := ht
  exact hy b hbk heb

end ZilberPink.RootElimination
