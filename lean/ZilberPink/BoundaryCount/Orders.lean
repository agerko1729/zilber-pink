import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Algebra.Polynomial.Taylor
import ZilberPink.CommonPole.Logarithms

/-!
# Comparing exponential polynomials on a strip

Compare the values of a polynomial at two points by
factoring it over the complex numbers. The ratio is controlled
by the distance between the points when the denominator is
evaluated away from the roots. Distinct exponential factors then separate
at a distance independent of the polynomial coefficients.
-/

namespace ZilberPink.IncidenceCount.Strip
open Filter Polynomial
noncomputable section

variable {P Q : Polynomial ℂ} {n m d : ℕ} {u v w : ℂ} {C ε : ℝ}

private theorem roots_compare (s : Multiset ℂ) (hC : 0 ≤ C)
    (h : ∀ a ∈ s, dist u a ≤ C * dist v a) :
    ‖(s.map (u - ·)).prod‖ ≤ C^s.card * ‖(s.map (v - ·)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (by simp)
    rw [dist_eq_norm, dist_eq_norm] at ha
    have hb := ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ]
    calc
      _ ≤ (C * ‖v - a‖) * (C^s.card * ‖(s.map (v - ·)).prod‖) :=
        mul_le_mul ha hb (norm_nonneg _) (by positivity)
      _ = _ := by ring

theorem poly_compare (hP : P.natDegree ≤ d) (hC : 1 ≤ C)
    (h : ∀ a ∈ P.roots, dist u a ≤ C * dist v a) :
    ‖P.eval u‖ ≤ C^d * ‖P.eval v‖ := by
  have hs := IsAlgClosed.splits P
  have h' := roots_compare P.roots (zero_le_one.trans hC) h
  rw [← hs.natDegree_eq_card_roots] at h'
  rw [hs.eval_eq_prod_roots, hs.eval_eq_prod_roots, norm_mul, norm_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h'.trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hC hP) (norm_nonneg _))) (norm_nonneg _)

def score (n : ℕ) (P : Polynomial ℂ) (z : ℂ) : ℝ := Real.exp (-(n:ℝ)*z.re) * ‖P.eval z‖

theorem score_nn (n : ℕ) (P : Polynomial ℂ) (z : ℂ) : 0 ≤ score n P z := by
  unfold score
  positivity

/-- Compare a competing term against a term that already won at w. -/
theorem transport_score (hp : P.natDegree ≤ d) (hq : Q.natDegree ≤ d)
    (hc : 1 ≤ C) (hp' : ∀ a ∈ P.roots, dist w a ≤ C * dist v a)
    (hq' : ∀ a ∈ Q.roots, dist v a ≤ C * dist w a)
    (h : score m Q w ≤ score n P w) :
    score m Q v ≤ C^(d+d) * Real.exp (-((m:ℝ)-n)*(v.re-w.re)) * score n P v := by
  have ha := poly_compare hp hc hp'
  have hb := poly_compare hq hc hq'
  unfold score at h ⊢
  calc
    _ ≤ Real.exp (-(m:ℝ)*v.re) * (C^d * ‖Q.eval w‖) := by gcongr
    _ = C^d * Real.exp (-(m:ℝ)*(v.re-w.re)) * (Real.exp (-(m:ℝ)*w.re) * ‖Q.eval w‖) := by
      rw [show -(m:ℝ)*v.re = -(m:ℝ)*(v.re-w.re) + -(m:ℝ)*w.re by ring, Real.exp_add]
      ring
    _ ≤ C^d * Real.exp (-(m:ℝ)*(v.re-w.re)) * (Real.exp (-(n:ℝ)*w.re) * ‖P.eval w‖) := by
      exact mul_le_mul_of_nonneg_left h (by positivity)
    _ ≤ C^d * Real.exp (-(m:ℝ)*(v.re-w.re)) * (Real.exp (-(n:ℝ)*w.re) * (C^d * ‖P.eval v‖)) := by gcongr
    _ = _ := by
      rw [show -(n:ℝ)*w.re = (n:ℝ)*(v.re-w.re) + -(n:ℝ)*v.re by ring, Real.exp_add,
        show -((m:ℝ)-n)*(v.re-w.re) = -(m:ℝ)*(v.re-w.re) + n*(v.re-w.re) by ring,
        Real.exp_add, pow_add]
      ring

private theorem decay (d : ℕ) (hε : 0 < ε) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ x ≥ D, (1+2*x)^d * Real.exp (-(x/2)) ≤ ε := by
  obtain ⟨A, hA⟩ := eventually_atTop.1
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero d).eventually
      (gt_mem_nhds (div_pos hε (by positivity : 0 < (6:ℝ)^d))))
  refine ⟨max 1 (2*A), le_max_left .., fun x hx => ?_⟩
  obtain ⟨hx, hy⟩ := max_le_iff.mp hx
  have hz := (lt_div_iff₀ (by positivity : 0 < (6:ℝ)^d)).mp (hA (x/2) (by linarith))
  calc
    _ ≤ (6*(x/2))^d * Real.exp (-(x/2)) := by gcongr; linarith
    _ ≤ _ := by rw [mul_pow, mul_assoc, mul_comm]; exact hz.le

theorem far_score (d : ℕ) {B ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 1 ≤ D ∧ ∀ {n m : ℕ} {P Q : Polynomial ℂ} {u v w : ℂ},
      P.natDegree ≤ d → Q.natDegree ≤ d →
      (∀ a ∈ P.roots, 1 ≤ dist v a) → (∀ a ∈ Q.roots, 1 ≤ dist w a) →
      |u.im| ≤ B → |w.im| ≤ B → D ≤ dist u w → 4 * dist u v ≤ dist u w →
      (n < m ∧ w.re ≤ u.re ∨ m < n ∧ u.re ≤ w.re) →
      score m Q w ≤ score n P w → score m Q v ≤ ε * score n P v := by
  obtain ⟨D, hD, hd⟩ := decay (d+d) hε
  refine ⟨max D (8*B), hD.trans (le_max_left ..), ?_⟩
  intro n m P Q u v w hp hq ha hb hu hw hX hv hor h
  obtain ⟨hX, hX'⟩ := max_le_iff.mp hX
  let X := dist u w
  have hn : 0 ≤ X := dist_nonneg
  have hm : dist v w ≤ 2*X := by
    have := dist_triangle v u w
    rw [dist_comm v u] at this
    linarith
  have he : X ≤ |u.re-w.re| + 2*B := by
    have ht := Complex.norm_le_abs_re_add_abs_im (u-w)
    rw [←dist_eq_norm, Complex.sub_re, Complex.sub_im] at ht
    exact ht.trans (by linarith [abs_sub u.im w.im])
  have hy : |u.re-v.re| ≤ dist u v := by
    simpa only [dist_eq_norm, Complex.sub_re] using Complex.abs_re_le_norm (u-v)
  have hg : X/2 ≤ ((m:ℝ)-n)*(v.re-w.re) := by
    obtain ⟨hl, hr⟩ := abs_le.mp hy
    rcases hor with ⟨h, h'⟩|⟨h, h'⟩
    · rw [abs_of_nonneg (sub_nonneg.mpr h')] at he
      have h₁ : (n:ℝ)+1 ≤ m := by exact_mod_cast h
      have h₂ : X/2 ≤ v.re-w.re := by linarith
      exact h₂.trans (le_mul_of_one_le_left (by linarith) (by linarith))
    · rw [abs_of_nonpos (sub_nonpos.mpr h')] at he
      have h₁ : (m:ℝ)+1 ≤ n := by exact_mod_cast h
      have h₂ : X/2 ≤ w.re-v.re := by linarith
      rw [show ((m:ℝ)-n)*(v.re-w.re) = ((n:ℝ)-m)*(w.re-v.re) by ring]
      exact h₂.trans (le_mul_of_one_le_left (by linarith) (by linarith))
  have hc {x y a : ℂ} (ht : dist x y ≤ 2*X) (hh : 1 ≤ dist y a) :
      dist x a ≤ (1+2*X)*dist y a := by
    nlinarith only [dist_triangle x y a, ht, hh, hn]
  have hf := transport_score hp hq (by linarith : 1 ≤ 1+2*X)
    (fun a h => hc (by rwa [dist_comm]) (ha a h)) (fun a h => hc hm (hb a h)) h
  refine hf.trans (mul_le_mul_of_nonneg_right (?_ : _ ≤ ε) (score_nn ..))
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
    (by positivity)).trans (hd X hX)

end
end ZilberPink.IncidenceCount.Strip

/-! Mark roots and the extreme samples for each maximal term. -/

namespace ZilberPink.IncidenceCount.Strip
open Polynomial
noncomputable section

private theorem extremes (E : Finset ℂ) :
    ∃ F ⊆ E, F.card ≤ 2 ∧ ∀ u ∈ E, ∃ l ∈ F, ∃ r ∈ F, l.re ≤ u.re ∧ u.re ≤ r.re := by
  classical
  by_cases h : E.Nonempty
  · obtain ⟨l, hl, hl'⟩ := E.exists_min_image Complex.re h
    obtain ⟨r, hr, hr'⟩ := E.exists_max_image Complex.re h
    refine ⟨{l, r}, by simp [Finset.insert_subset_iff, hl, hr], ?_, fun u hu => ?_⟩
    · simpa using Finset.card_insert_le l {r}
    exact ⟨l, by simp, r, by simp, hl' _ hu, hr' _ hu⟩
  exact ⟨∅, by simp, by simp, fun _ hu => (h ⟨_, hu⟩).elim⟩

private theorem score_pos {P : Polynomial ℂ} (hp : P ≠ 0) (n : ℕ) {z : ℂ}
    (hz : ∀ a ∈ P.roots, 1 ≤ dist z a) : 0 < score n P z := by
  apply mul_pos (Real.exp_pos _) (norm_pos_iff.mpr ?_)
  intro h
  have := hz z ((mem_roots hp).mpr h)
  rw [dist_self] at this
  linarith

private theorem root_bounds {u v a : ℂ} (h : 2 ≤ dist u a) (h' : 4 * dist u v ≤ dist u a) :
    1 ≤ dist v a ∧ dist v a ≤ 2 * dist u a ∧ dist u a ≤ 2 * dist v a := by
  have ha := dist_triangle u v a
  have hb := dist_triangle v u a
  rw [dist_comm v u] at hb
  exact ⟨by linarith, by linarith, by linarith⟩

/-- On the disk avoiding all marks, one term stays nonvanishing,
other terms of the same order have bounded ratios, and all terms
of a different order are relatively small. -/
theorem marks (d : ℕ) {B ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℝ, 2 ≤ D ∧ ∀ (J : Type) [Fintype J] (n : J → ℕ) (P : J → Polynomial ℂ),
      (∀ j, (P j).natDegree ≤ d) → (∃ j, P j ≠ 0) →
      ∀ E : Finset ℂ, (∀ t ∈ E, |t.im| ≤ B) →
      ∃ S : Finset ℂ, S.card ≤ Fintype.card J * (d+2) ∧
        ∀ u ∈ E, (∀ a ∈ S, D ≤ dist u a) → ∃ j, ∀ v : ℂ, (∀ a ∈ S, 4 * dist u v ≤ dist u a) →
          0 < score (n j) (P j) v ∧ ∀ i,
            score (n i) (P i) v ≤ (if n i = n j then (2:ℝ)^(d+d) else ε) * score (n j) (P j) v := by
  classical
  obtain ⟨D, _, hd⟩ := far_score d (B:=B) hε
  refine ⟨max 2 D, le_max_left .., ?_⟩
  rintro J _ n P hp ⟨j₀, hj₀⟩ E he
  let c i x := score (n i) (P i) x
  let F j := E.filter fun x => (∀ i a, a ∈ (P i).roots → 1 ≤ dist x a) ∧ ∀ i, c i x ≤ c j x
  choose T ht hk hext using fun j => extremes (F j)
  let S := Finset.univ.biUnion fun j => (P j).roots.toFinset ∪ T j
  have hs (j) : ((P j).roots.toFinset ∪ T j).card ≤ d+2 :=
    (Finset.card_union_le ..).trans (Nat.add_le_add
      ((Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (hp j))) (hk j))
  refine ⟨S, Finset.card_biUnion_le.trans ?_, fun u hu hD => ?_⟩
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hs j)
  have hroot (i : J) (a : ℂ) (ha : a ∈ (P i).roots) : a ∈ S :=
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Finset.mem_union_left _ (Multiset.mem_toFinset.mpr ha)⟩
  have hu' (i a) (ha : a ∈ (P i).roots) : 1 ≤ dist u a :=
    le_trans (by norm_num : (1:ℝ) ≤ 2) ((le_max_left ..).trans (hD a (hroot i a ha)))
  obtain ⟨j, _, hj⟩ := Finset.univ.exists_max_image (fun i => c i u) ⟨j₀, Finset.mem_univ _⟩
  have hw : u ∈ F j := Finset.mem_filter.mpr ⟨hu, hu', fun i => hj i (Finset.mem_univ _)⟩
  have hn : P j ≠ 0 := by
    have h := (score_pos hj₀ (n j₀) (hu' j₀)).trans_le (hj j₀ (Finset.mem_univ _))
    intro h'
    simp [c, score, h'] at h
  refine ⟨j, fun v hv => ?_⟩
  have hdist (i a) (ha : a ∈ (P i).roots) := root_bounds
    ((le_max_left ..).trans (hD a (hroot i a ha))) (hv a (hroot i a ha))
  have hv' (a) (ha : a ∈ (P j).roots) := (hdist j a ha).1
  refine ⟨score_pos hn _ hv', fun i => ?_⟩
  by_cases h : n i = n j
  · rw [if_pos h]
    have h' := transport_score (hp j) (hp i) (by norm_num : (1:ℝ) ≤ 2)
      (fun a ha => (hdist j a ha).2.2) (fun a ha => (hdist i a ha).2.1) (hj i (Finset.mem_univ _))
    simpa only [h, sub_self, neg_zero, zero_mul, Real.exp_zero, mul_one] using h'
  rw [if_neg h]
  obtain ⟨l, hl, r, hr, hl', hr'⟩ := hext j u hw
  have apply_far (w : ℂ) (hw : w ∈ T j)
      (ho : n j < n i ∧ w.re ≤ u.re ∨ n i < n j ∧ u.re ≤ w.re) :
      c i v ≤ ε * c j v := by
    obtain ⟨hw', ha, hb⟩ := Finset.mem_filter.mp (ht j hw)
    have hwS : w ∈ S := Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Finset.mem_union_right _ hw⟩
    exact hd (hp j) (hp i) hv' (ha i) (he u hu) (he w hw')
      ((le_max_right ..).trans (hD w hwS)) (hv w hwS) ho (hb i)
  rcases lt_or_gt_of_ne h with h|h
  · exact apply_far r hr (.inr ⟨h, hr'⟩)
  exact apply_far l hl (.inl ⟨h, hl'⟩)

end
end ZilberPink.IncidenceCount.Strip

/-!
# Separation to arbitrary polynomial accuracy

At a sample with a large disk free of marks, test a competing
term at a real translate where its exponential factor is
larger. The root distances change by at most a constant factor.
-/

namespace ZilberPink.IncidenceCount.Strip
open Polynomial Filter
noncomputable section

private theorem power_decay (d k : ℕ) :
    ∃ A : ℝ, 2 ≤ A ∧ ∀ H ≥ A, (2:ℝ)^(d+d) * Real.exp (-(H/4)) ≤ (H^k)⁻¹ := by
  let C := (2:ℝ)^(d+d)*4^k
  have hC : 0 < C := by unfold C; positivity
  obtain ⟨D, hD⟩ := eventually_atTop.1
    ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).eventually (gt_mem_nhds (one_div_pos.mpr hC)))
  refine ⟨max 2 (4*D), le_max_left .., fun H hH => ?_⟩
  obtain ⟨hH, hd⟩ := max_le_iff.mp hH
  have h := (lt_div_iff₀ hC).mp (hD (H/4) (by linarith))
  rw [←one_div, le_div_iff₀ (by positivity)]
  rw [show H^k = 4^k * (H/4)^k by rw [←mul_pow]; congr 1; ring]
  unfold C at h
  linarith only [h]

private theorem translate_order {H : ℝ} (hH : 0 ≤ H) (u : ℂ) {n m : ℕ} (hne : n ≠ m) :
    ∃ v : ℂ, 4 * dist u v ≤ H ∧ H/4 ≤ ((n:ℝ)-m)*(u.re-v.re) := by
  let c := H/4
  have hc : 0 ≤ c := by unfold c; positivity
  have he : c = H/4 := rfl
  rcases lt_or_gt_of_ne hne with h|h
  · have hk : (n:ℝ)+1 ≤ m := by exact_mod_cast h
    refine ⟨u+c, ?_, ?_⟩
    · rw [dist_eq_norm, show u-(u+c) = -(c:ℂ) by ring, norm_neg, Complex.norm_real, Real.norm_of_nonneg hc]
      linarith
    rw [Complex.add_re, Complex.ofReal_re]
    nlinarith only [he, mul_le_mul_of_nonneg_right hk hc]
  have hk : (m:ℝ)+1 ≤ n := by exact_mod_cast h
  refine ⟨u-c, ?_, ?_⟩
  · rw [dist_eq_norm, sub_sub_cancel, Complex.norm_real, Real.norm_of_nonneg hc]
    linarith
  rw [Complex.sub_re, Complex.ofReal_re]
  nlinarith only [he, mul_le_mul_of_nonneg_right hk hc]

theorem power_marks (B : ℝ) (d k : ℕ) :
    ∃ A : ℝ, ∀ H ≥ A, ∀ (J : Type) [Fintype J] (n : J → ℕ) (P : J → Polynomial ℂ),
      (∀ j, (P j).natDegree ≤ d) → (∃ j, P j ≠ 0) →
      ∀ E : Finset ℂ, (∀ t ∈ E, |t.im| ≤ B) →
      ∃ S : Finset ℂ, S.card ≤ Fintype.card J * (2*d+2) ∧
        ∀ u ∈ E, (∀ a ∈ S, H ≤ dist u a) → ∃ j, 0 < score (n j) (P j) u ∧ ∀ i,
          score (n i) (P i) u ≤ (if n i = n j then (2:ℝ)^(d+d) else (H^k)⁻¹) * score (n j) (P j) u := by
  classical
  obtain ⟨D, hD, hd⟩ := marks d (B:=B) zero_lt_one
  obtain ⟨A, hA, ha⟩ := power_decay d k
  refine ⟨max A D, ?_⟩
  intro H hH J _ n P hp hn E he
  obtain ⟨hH, hD'⟩ := max_le_iff.mp hH
  have h₀ : 0 ≤ H := by linarith
  obtain ⟨S, hS, h⟩ := hd J n P hp hn E he
  let T := Finset.univ.biUnion (fun j => (P j).roots.toFinset)
  have ht : T.card ≤ Fintype.card J*d := Finset.card_biUnion_le.trans (by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ =>
      (Multiset.toFinset_card_le (P j).roots).trans ((Polynomial.card_roots' _).trans (hp j)))
  refine ⟨S ∪ T, (Finset.card_union_le ..).trans ((Nat.add_le_add hS ht).trans_eq (by ring)), fun u hu hf => ?_⟩
  have h₁ (a) (ha : a ∈ S) := hf a (Finset.mem_union_left _ ha)
  have h₂ (j a) (ha : a ∈ (P j).roots) : H ≤ dist u a :=
    hf a (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, Multiset.mem_toFinset.mpr ha⟩))
  obtain ⟨j, hj⟩ := h u hu (fun a hs => hD'.trans (h₁ a hs))
  have hc := hj u (by simp)
  refine ⟨j, hc.1, fun i => ?_⟩
  by_cases he : n i = n j
  · simpa only [if_pos he] using hc.2 i
  rw [if_neg he]
  obtain ⟨v, hv, hv'⟩ := translate_order h₀ u he
  have hu' := (hj v (fun a hs => hv.trans (h₁ a hs))).2 i
  rw [if_neg he, one_mul] at hu'
  have hr (j a) (ha : a ∈ (P j).roots) : dist v a ≤ 2*dist u a ∧ dist u a ≤ 2*dist v a := by
    have he := dist_triangle v u a
    rw [dist_comm v u] at he
    have hh := h₂ j a ha
    exact ⟨by linarith, by linarith [dist_triangle u v a]⟩
  have hh := transport_score (hp j) (hp i) (by norm_num : (1:ℝ) ≤ 2)
    (fun a h => (hr j a h).1) (fun a h => (hr i a h).2) hu'
  refine hh.trans (mul_le_mul_of_nonneg_right (?_ : _ ≤ _) (score_nn ..))
  exact (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity)).trans (ha H hH)

end
end ZilberPink.IncidenceCount.Strip

/-! Distinct orders and analytic units from a convergent disk expansion. -/

namespace ZilberPink.IncidenceCount.Strip

open Metric Filter
open scoped Topology
noncomputable section

structure Model (p : ℕ) where
  n : Fin p → ℕ
  inj : Function.Injective n
  U : Fin p → ℂ → ℂ
  analytic : ∀ i, AnalyticAt ℂ (U i) 0
  unit : ∀ i, U i 0 = 1

variable {p : ℕ} (M : Model p)

namespace Model

def term (i : Fin p) (P : Polynomial ℂ) (z : ℂ) : ℂ :=
  Complex.exp (-z)^M.n i * P.eval z * M.U i (Complex.exp (-z))

def value (P : Fin p → Polynomial ℂ) (z : ℂ) : ℂ := ∑ i, M.term i (P i) z

theorem deep {P : ℂ → Prop} (h : ∀ᶠ t in 𝓝 0, P t) :
    ∃ A : ℝ, ∀ t : ℂ, A ≤ t.re → P (Complex.exp (-t)) := by
  obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp h
  refine ⟨1 - Real.log r, fun t ht => h ?_⟩
  rw [dist_zero_right, Complex.norm_exp, Complex.neg_re, ←Real.exp_log hr, Real.exp_lt_exp]
  linarith

theorem bounds :
    ∃ A : ℝ, ∀ v : ℂ, A ≤ v.re → ∀ i Q, AnalyticAt ℂ (M.term i Q) v ∧
      score (M.n i) Q v / 2 ≤ ‖M.term i Q v‖ ∧ ‖M.term i Q v‖ ≤ 2 * score (M.n i) Q v := by
  have h (i : Fin p) : ∀ᶠ z in 𝓝 (0:ℂ), AnalyticAt ℂ (M.U i) z ∧ 1/2 ≤ ‖M.U i z‖ ∧ ‖M.U i z‖ ≤ 2 := by
    have hu := (M.analytic i).continuousAt.norm
    have ha : (1/2:ℝ) < ‖M.U i 0‖ := by rw [M.unit, norm_one]; norm_num
    have hb : ‖M.U i 0‖ < 2 := by rw [M.unit, norm_one]; norm_num
    filter_upwards [(M.analytic i).eventually_analyticAt, hu.eventually (lt_mem_nhds ha),
      hu.eventually (gt_mem_nhds hb)] with z hz h₁ h₂
    exact ⟨hz, h₁.le, h₂.le⟩
  obtain ⟨A, hA⟩ := deep (eventually_all.mpr h)
  refine ⟨A, fun v hv i Q => ?_⟩
  obtain ⟨ht, hl, hu⟩ := hA v hv i
  have he : AnalyticAt ℂ (fun z : ℂ => Complex.exp (-z)) v := analyticAt_id.neg.cexp
  refine ⟨((he.pow _).mul (AnalyticOnNhd.eval_polynomial Q v (Set.mem_univ _))).mul
    (ht.comp_of_eq he rfl), ?_⟩
  have hk : ‖M.term i Q v‖ = score (M.n i) Q v * ‖M.U i (Complex.exp (-v))‖ := by
    simp only [term, norm_mul, norm_pow, Complex.norm_exp, Complex.neg_re, ←Real.exp_nat_mul, score, neg_mul, mul_neg]
  rw [hk]
  exact ⟨by linarith [mul_le_mul_of_nonneg_left hl (score_nn (M.n i) Q v)],
    by linarith [mul_le_mul_of_nonneg_left hu (score_nn (M.n i) Q v)]⟩

/-- The analytic coefficients of all other columns can be divided by
one column with a uniform bound throughout the specified disk. -/
theorem ratios (d : ℕ) (B : ℝ) :
    ∃ A D C : ℝ, 2 ≤ D ∧ 1 ≤ C ∧ ∀ (J : Type) [Fintype J] (P : J → Fin p → Polynomial ℂ),
      (∀ j i, (P j i).natDegree ≤ d) → (∃ j i, P j i ≠ 0) →
      ∀ E : Finset ℂ, (∀ t ∈ E, |t.im| ≤ B) →
      ∃ S : Finset ℂ, S.card ≤ Fintype.card J * p * (d+2) ∧
        ∀ u ∈ E, (∀ a ∈ S, D ≤ dist u a) → ∃ j, ∀ v : ℂ,
          A ≤ v.re → (∀ a ∈ S, 4 * dist u v ≤ dist u a) →
          M.value (P j) v ≠ 0 ∧ ∀ i, AnalyticAt ℂ (M.value (P i)) v ∧
            ‖M.value (P i) v‖ ≤ C * ‖M.value (P j) v‖ := by
  classical
  let ε : ℝ := 1/(8*((p:ℝ)+1))
  have hε : 0 < ε := by unfold ε; positivity
  have he : (p:ℝ) * (2*ε) ≤ 1/4 := by
    have ha : ((p:ℝ)+1)*(2*ε) = 1/4 := by unfold ε; field_simp; ring
    linarith
  let H := (2:ℝ)^(d+d)
  have hh : 1 ≤ H := one_le_pow₀ (by norm_num)
  obtain ⟨A, hA⟩ := M.bounds
  obtain ⟨D, hD, hd⟩ := marks d (B:=B) hε
  refine ⟨A, D, 8*H+1, hD, by linarith, ?_⟩
  rintro J _ P hP ⟨j, i, hi⟩ E hE
  obtain ⟨S, hS, h⟩ := hd (J × Fin p) (fun a => M.n a.2) (fun a => P a.1 a.2)
    (fun a => hP a.1 a.2) ⟨(j, i), hi⟩ E hE
  refine ⟨S, by simpa only [Fintype.card_prod, Fintype.card_fin] using hS, fun u hu hu' => ?_⟩
  obtain ⟨⟨j, i⟩, hf⟩ := h u hu hu'
  refine ⟨j, fun v hv hv' => ?_⟩
  obtain ⟨hp, hcomp⟩ := hf v hv'
  let c := score (M.n i) (P j i) v
  change 0 < c at hp
  let T := Finset.univ.erase i
  let Y (a : J) (b : Fin p) := M.term b (P a b) v
  have hb (a b) := hA v hv b (P a b)
  have hm (a b) : score (M.n b) (P a b) v ≤ (if b = i then H else ε)*c := by
    simpa only [M.inj.eq_iff] using hcomp (a, b)
  have htail (a : J) : ‖∑ b ∈ T, Y a b‖ ≤ c/4 := by
    have ht : (T.card:ℝ) ≤ p := by
      exact_mod_cast (show T.card ≤ p by simpa using Finset.card_le_univ T)
    calc
      _ ≤ ∑ b ∈ T, ‖Y a b‖ := norm_sum_le ..
      _ ≤ ∑ _b ∈ T, 2*(ε*c) := Finset.sum_le_sum fun b hb' => by
        have ha := hm a b
        rw [if_neg (Finset.mem_erase.mp hb').1] at ha
        exact (hb a b).2.2.trans (mul_le_mul_of_nonneg_left ha (by norm_num))
      _ ≤ (p:ℝ)*(2*(ε*c)) := by rw [Finset.sum_const, nsmul_eq_mul]; gcongr
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right he hp.le]
  have hy (a) : M.value (P a) v = Y a i + ∑ b ∈ T, Y a b :=
    (Finset.add_sum_erase Finset.univ (Y a) (Finset.mem_univ i)).symm
  have hl : c/4 ≤ ‖M.value (P j) v‖ := by
    have ha := norm_sub_le (M.value (P j) v) (∑ b ∈ T, Y j b)
    rw [show M.value (P j) v - ∑ b ∈ T, Y j b = Y j i by rw [hy, add_sub_cancel_right]] at ha
    have ht : c/2 ≤ ‖Y j i‖ := (hb j i).2.1
    linarith [htail j]
  refine ⟨norm_pos_iff.mp (by linarith), fun a => ⟨Finset.analyticAt_fun_sum _ fun b _ => (hb a b).1, ?_⟩⟩
  have ht := hm a i
  rw [if_pos rfl] at ht
  have ha : ‖Y a i‖ ≤ 2*(H*c) := (hb a i).2.2.trans (mul_le_mul_of_nonneg_left ht (by norm_num))
  rw [hy a]
  nlinarith only [norm_add_le (Y a i) (∑ b ∈ T, Y a b), ha, htail a,
    mul_le_mul_of_nonneg_left hl (by linarith : 0 ≤ 8*H+1)]

end Model
end
end ZilberPink.IncidenceCount.Strip

/-! A compact analytic family for all bounded translates of a strip. -/

namespace ZilberPink.IncidenceCount.Strip.Model

open Filter Polynomial
open scoped Topology
noncomputable section

variable {p d : ℕ} (M : Model p)

def basis (d : ℕ) (i : Fin ((d+1)*p)) (x : ℂ × ℂ) : ℂ :=
  let a := finProdFinEquiv.symm i
  Complex.exp x.2 ^ M.n a.2 * M.U a.2 (x.1 * Complex.exp x.2) * x.2 ^ a.1.val

theorem basis_an (i : Fin ((d+1)*p)) : AnalyticAt ℂ (M.basis d i) (0, 0) := by
  let a := finProdFinEquiv.symm i
  have h : AnalyticAt ℂ (fun x : ℂ × ℂ => Complex.exp x.2) (0, 0) := analyticAt_snd.cexp
  exact ((h.pow _).mul ((M.analytic a.2).comp_of_eq (analyticAt_fst.mul h) (by simp))).mul
    (analyticAt_snd.pow _)

private theorem expansion (a : Fin ((d+1)*p) → ℂ) (s z : ℂ) :
    IncidenceCount.value (M.basis d) a s z =
      ∑ l : Fin (d+1), (∑ i, a (finProdFinEquiv (l, i)) * Complex.exp z ^ M.n i *
        M.U i (s * Complex.exp z)) * z^l.val := by
  rw [IncidenceCount.value, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  simp only [basis, Equiv.symm_apply_apply, Finset.sum_mul, mul_assoc]

theorem basis_indep (a : Fin ((d+1)*p) → ℂ)
    (he : ∀ᶠ z in 𝓝 0, IncidenceCount.value (M.basis d) a 0 z = 0) : a = 0 := by
  have ht : Tendsto Complex.log (𝓝 1) (𝓝 0) := by
    simpa using (analyticAt_clog Complex.one_mem_slitPlane).continuousAt.tendsto
  have h := independent_log M.inj (a := fun l j => a (finProdFinEquiv (l, j))) (by
    filter_upwards [ht.eventually he, eventually_ne_nhds one_ne_zero] with z hz hn
    simpa only [expansion, Complex.exp_log hn, zero_mul, M.unit, mul_one] using hz)
  funext i
  obtain ⟨⟨l, j⟩, rfl⟩ := finProdFinEquiv.surjective i
  exact h l j

def vector (P : Fin p → Polynomial ℂ) (u : ℂ) (i : Fin ((d+1)*p)) : ℂ :=
  let a := finProdFinEquiv.symm i
  Complex.exp (-u)^M.n a.2 * (-1)^a.1.val * (taylor u (P a.2)).coeff a.1.val

theorem vector_ne {P : Fin p → Polynomial ℂ} (hp : ∀ i, (P i).natDegree ≤ d) {i : Fin p} (hi : P i ≠ 0) (u : ℂ) :
    M.vector (d := d) P u ≠ 0 := by
  intro h
  let l : Fin (d+1) := ⟨(P i).natDegree, Nat.lt_succ_of_le (hp i)⟩
  have he := congrFun h (finProdFinEquiv (l, i))
  simp only [vector, Equiv.symm_apply_apply, Pi.zero_apply, l, coeff_taylor_natDegree] at he
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (Complex.exp_ne_zero _)) (pow_ne_zero _ (by norm_num)))
    (leadingCoeff_ne_zero.mpr hi) he

theorem translate {P : Fin p → Polynomial ℂ} (hp : ∀ i, (P i).natDegree ≤ d) (u z : ℂ) :
    IncidenceCount.value (M.basis d) (M.vector (d := d) P u) (Complex.exp (-u)) z = M.value P (u-z) := by
  rw [expansion, value]
  simp only [Finset.sum_mul, vector, Equiv.symm_apply_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have h : (taylor u (P i)).natDegree < d+1 := by rw [natDegree_taylor]; exact Nat.lt_succ_of_le (hp i)
  have he : (P i).eval (u-z) = ∑ l : Fin (d+1), (taylor u (P i)).coeff l.val * (-z)^l.val := by
    rw [show u-z = -z+u by ring, ←taylor_eval, eval_eq_sum_range' h, ←Fin.sum_univ_eq_sum_range]
  rw [term, he, show -(u-z) = -u+z by ring, Complex.exp_add, mul_pow, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show (-z)^l.val = (-1)^l.val * z^l.val by rw [←mul_pow, neg_one_mul]]
  ring

end
end ZilberPink.IncidenceCount.Strip.Model
