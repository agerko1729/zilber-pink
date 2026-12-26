import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Order.Zorn
import Mathlib.Tactic.Linarith

/-!
# Positive multiplicative functionals

Normalized sums of shifts of a positive function act projectively.
On a minimal compact invariant family these actions are surjective.
Lifting a coordinate minimum through a sum then gives equality
on all the shifts in the sum.

This argument for the envelope in OpenAI, *Adelic comparison for
tensors and Hodge filtrations*, §A7 uses normalized shifts in place
of derivatives with respect to multiplicities.
-/

namespace ZilberPink.Spectrum.Envelope
open Set
noncomputable section
variable {X : Type*} (m : X → X → X)

def mean (s : Finset X) (f : X → ℝ) (x : X) : ℝ :=
  (∑ a ∈ s, f (m a x)) / (∑ a ∈ s, f a)

structure Stable (C : Set (X → ℝ)) : Prop where
  compact : IsCompact C
  nonempty : C.Nonempty
  act : ∀ f ∈ C, ∀ s : Finset X, s.Nonempty → mean m s f ∈ C

variable {m} {C : Set (X → ℝ)}

private theorem Stable.minimal (h : Stable m C) :
    ∃ D ⊆ C, Minimal (Stable m) D := by
  refine zorn_superset_nonempty {D | Stable m D} ?_ C h
  intro S hs hc ⟨A, ha⟩
  haveI : Nonempty S := ⟨⟨A, ha⟩⟩
  have hk D (hd : D ∈ S) : IsCompact D := (hs hd).compact
  have hf D (hd : D ∈ S) := (hk D hd).isClosed
  refine ⟨⋂₀ S, ⟨(hk A ha).of_isClosed_subset (isClosed_sInter hf) (sInter_subset_of_mem ha),
    IsCompact.nonempty_sInter_of_directed_nonempty_isCompact_isClosed (show IsChain (· ⊇ ·) S from hc.symm).directedOn
      (fun _ hi => (hs hi).nonempty) hk hf, ?_⟩, fun _ hi => sInter_subset_of_mem hi⟩
  exact fun f hg s hn D hd => (hs hd).act f (hg D hd) s hn

private theorem continuous_mean (hp : ∀ f ∈ C, ∀ x, 0 < f x) (s : Finset X) (hn : s.Nonempty) :
    ContinuousOn (mean m s) C := by
  apply continuousOn_pi.mpr
  intro x
  exact (continuous_finsetSum _ fun a _ => continuous_apply (m a x)).continuousOn.div
    (continuous_finsetSum _ fun a _ => continuous_apply a).continuousOn
    (fun f hf => (Finset.sum_pos (fun i _ => hp f hf i) hn).ne')

private theorem commute (f : X → ℝ) (hp : ∀ x, 0 < f x)
    (hc : ∀ a b, f (m a b) = f (m b a))
    (hs : ∀ a b x, f (m a (m b x)) = f (m b (m a x)))
    (s t : Finset X) (sn : s.Nonempty) (tn : t.Nonempty) :
    mean m s (mean m t f) = mean m t (mean m s f) := by
  funext x
  have expand (u v : Finset X) (hv : v.Nonempty) :
      mean m u (mean m v f) x =
        (∑ i ∈ u, ∑ j ∈ v, f (m j (m i x))) / (∑ i ∈ u, ∑ j ∈ v, f (m j i)) := by
    simp only [mean, ← Finset.sum_div]
    exact div_div_div_cancel_right₀ (Finset.sum_pos (fun i _ => hp i) hv).ne' _ _
  rw [expand s t tn, expand t s sn]
  congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hs i j x
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hc i j

variable (hp : ∀ f ∈ C, ∀ x, 0 < f x)
  (hc : ∀ f ∈ C, ∀ a b, f (m a b) = f (m b a))
  (hs : ∀ f ∈ C, ∀ a b x, f (m a (m b x)) = f (m b (m a x)))
include hp hc hs

private theorem onto (h : Minimal (Stable m) C) (s : Finset X) (hn : s.Nonempty) :
    C ⊆ mean m s '' C := by
  refine h.2 ⟨h.1.compact.image_of_continuousOn (continuous_mean hp s hn),
    h.1.nonempty.image _, ?_⟩ (image_subset_iff.mpr fun x hx => h.1.act x hx s hn)
  rintro _ ⟨f, hf, rfl⟩ t ht
  exact ⟨mean m t f, h.1.act _ hf _ ht, commute f (hp _ hf) (hc _ hf) (hs _ hf) s t hn ht⟩

private theorem homogeneous (h : Minimal (Stable m) C) (a : X) :
    ∃ t : ℝ, ∀ f ∈ C, ∀ x, f (m a x) = t * f x := by
  classical
  obtain ⟨u, hu, hl⟩ := h.1.compact.exists_isMinOn h.1.nonempty (continuous_apply a).continuousOn
  let t := u a
  have hlow (f) (hf : f ∈ C) (x) : t * f x ≤ f (m a x) := by
    have hv : t ≤ mean m {x} f a := hl (h.1.act f hf {x} (by simp))
    simpa only [mean, Finset.sum_singleton, le_div_iff₀ (hp f hf x), hc f hf x a] using hv
  let E (x : X) := {f : X → ℝ | f (m a x) = t * f x}
  have he (x) : IsClosed (E x) :=
    isClosed_eq (continuous_apply _) (continuous_const.mul (continuous_apply _))
  have hfip (s : Finset X) : (C ∩ ⋂ x ∈ s, E x).Nonempty := by
    let v := insert a s
    have hv : v.Nonempty := Finset.insert_nonempty _ _
    obtain ⟨f, hf, heq⟩ := onto hp hc hs h v hv hu
    have hx : t * (∑ x ∈ v, f x) = ∑ x ∈ v, f (m a x) := by
      have hsum := congrFun heq a
      rw [mean, div_eq_iff (Finset.sum_pos (fun i _ => hp f hf i) hv).ne'] at hsum
      rw [← hsum]
      exact Finset.sum_congr rfl fun x _ => hc _ hf x a
    rw [Finset.mul_sum] at hx
    have ho := (Finset.sum_eq_sum_iff_of_le (fun x _ => hlow f hf x)).mp hx
    exact ⟨f, hf, mem_iInter₂.mpr fun x hxs => (ho x (Finset.mem_insert_of_mem hxs)).symm⟩
  have heig : Stable m (C ∩ ⋂ x, E x) := by
    refine ⟨h.1.compact.inter_right (isClosed_iInter he),
      h.1.compact.inter_iInter_nonempty E he hfip, ?_⟩
    rintro f ⟨hf, hg⟩ s hn
    refine ⟨h.1.act f hf s hn, mem_iInter.mpr fun x => ?_⟩
    change mean m s f (m a x) = t * mean m s f x
    rw [mean, mean, ← mul_div_assoc, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun y _ => (hs f hf y a x).trans (mem_iInter.mp hg (m y x))
  exact ⟨t, fun f hf x => mem_iInter.mp (h.2 heig inter_subset_left hf).2 x⟩

theorem Stable.character (h : Stable m C) (e : X)
    (hu : ∀ f ∈ C, f e = 1 ∧ ∀ x, f (m x e) = f x) :
    ∃ f ∈ C, ∀ a x, f (m a x) = f a * f x := by
  obtain ⟨D, hd, hm⟩ := h.minimal
  obtain ⟨f, hf⟩ := hm.1.nonempty
  refine ⟨f, hd hf, fun a x => ?_⟩
  obtain ⟨t, ht⟩ := homogeneous (fun g hg => hp g (hd hg)) (fun g hg => hc g (hd hg))
    (fun g hg => hs g (hd hg)) hm a
  have he := ht f hf e
  rw [(hu _ (hd hf)).2, (hu _ (hd hf)).1, mul_one] at he
  rw [he, ht f hf x]


end
end ZilberPink.Spectrum.Envelope

/-!
## A character attaining the lower rate of growth

Work before quotienting by changes of labels. Multiplication
need only be commutative and associative as seen by the cost.
We retain each linear inequality in three variables that holds
for the cost after multiplying by every other factor.
-/

namespace ZilberPink.Spectrum.Envelope
open Set
noncomputable section
variable {X : Type*} (m : X → X → X) (e : X) (R : X → ℝ)

def state : Set (X → ℝ) :=
  {f | f e = 1 ∧ ∀ (x y z : X) (u v : ℝ),
    (∀ a, R (m a x) ≤ u*R (m a y) + v*R (m a z)) → f x ≤ u*f y + v*f z}

structure Cost : Prop where
  one : R e = 1
  unit : ∀ x, R (m x e) = R x
  assoc : ∀ a b x, R (m a (m b x)) = R (m (m a b) x)
  comm : ∀ a b x, R (m x (m a b)) = R (m x (m b a))
  swap : ∀ a b x y, R (m y (m a (m b x))) = R (m y (m b (m a x)))
  growth : ∀ x, ∃ t : ℝ, 0 < t ∧ ∀ a, t*R a ≤ R (m a x) ∧ R (m a x) ≤ R x*R a

variable {m e R} {f : X → ℝ}
local notation "C" => state m e R

theorem inherit_le (hf : f ∈ C) {x y : X} {u : ℝ}
    (h : ∀ a, R (m a x) ≤ u*R (m a y)) : f x ≤ u*f y := by
  simpa only [zero_mul, add_zero] using hf.2 x y y u 0 (by simpa using h)

theorem inherit_eq (hf : f ∈ C) {x y : X}
    (h : ∀ a, R (m a x) = R (m a y)) : f x = f y := by
  have aux {p q} (h : ∀ a, R (m a p) ≤ R (m a q)) : f p ≤ f q := by
    simpa only [one_mul] using inherit_le (u := 1) hf (by simpa using h)
  exact le_antisymm (aux fun a => (h a).le) (aux fun a => (h a).ge)

theorem closed_state : IsClosed C := by
  apply isClosed_of_closure_subset
  intro g hg
  exact ⟨closure_minimal (fun _ hf => hf.1) (isClosed_eq (continuous_apply e) continuous_const) hg,
    fun x y z u v h => closure_minimal (t := {f : X → ℝ | f x ≤ u*f y + v*f z})
      (fun _ hf => hf.2 x y z u v h)
      (isClosed_le (continuous_apply x)
        ((continuous_const.mul (continuous_apply y)).add (continuous_const.mul (continuous_apply z)))) hg⟩

namespace Cost
variable (h : Cost m e R)
include h

theorem bounds (hf : f ∈ C) (x : X) : 0 < f x ∧ f x ≤ R x := by
  obtain ⟨t, ht, hb⟩ := h.growth x
  have hu := inherit_le hf (x := x) (y := e) (u := R x) fun a => by rw [h.unit]; exact (hb a).2
  have hl := inherit_le hf (x := e) (y := x) (u := t⁻¹) fun a => by
    rw [h.unit, inv_mul_eq_div, le_div_iff₀ ht, mul_comm]
    exact (hb a).1
  rw [hf.1, inv_mul_eq_div, le_div_iff₀ ht, one_mul] at hl
  rw [hf.1, mul_one] at hu
  exact ⟨ht.trans_le hl, hu⟩

theorem compact_state : IsCompact C :=
  (isCompact_pi_infinite fun x => isCompact_Icc (a := (0 : ℝ)) (b := R x)).of_isClosed_subset
    closed_state (fun _ hf x => ⟨(h.bounds hf x).1.le, (h.bounds hf x).2⟩)

theorem unit_state (hf : f ∈ C) (x : X) : f (m x e) = f x :=
  inherit_eq hf fun a => (h.assoc a x e).trans (h.unit _)

theorem fold_state (hf : f ∈ C) (s : Finset X) (hn : s.Nonempty) : mean m s f ∈ C := by
  have hp := Finset.sum_pos (fun x _ => (h.bounds hf x).1) hn
  refine ⟨by simp only [mean, h.unit_state hf, div_self hp.ne'], fun x y z u v hg => ?_⟩
  have hh (a) : f (m a x) ≤ u*f (m a y) + v*f (m a z) :=
    hf.2 _ _ _ _ _ fun b => by simp only [h.assoc]; exact hg _
  simp only [mean, ← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right hp,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => hh i

theorem eigen_above (a : X) (r : ℝ)
    (hf : ∃ f ∈ C, ∀ x, r*f x ≤ f (m a x)) :
    ∃ f ∈ C, r ≤ f a ∧ ∀ x y, f (m x y) = f x * f y := by
  let E (x : X) := {f : X → ℝ | r*f x ≤ f (m a x)}
  have he (x) : IsClosed (E x) :=
    isClosed_le (continuous_const.mul (continuous_apply x)) (continuous_apply (m a x))
  have hc : Stable m (C ∩ ⋂ x, E x) := by
    refine ⟨h.compact_state.inter_right (isClosed_iInter he), ?_, ?_⟩
    · obtain ⟨f, hu, hv⟩ := hf
      exact ⟨f, hu, mem_iInter.mpr hv⟩
    rintro f ⟨hu, hv⟩ s hn
    refine ⟨h.fold_state hu s hn, mem_iInter.mpr fun x => ?_⟩
    change r * mean m s f x ≤ mean m s f (m a x)
    rw [mean, mean, ← mul_div_assoc, Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (Finset.sum_nonneg fun i _ => (h.bounds hu i).1.le)
    apply Finset.sum_le_sum
    intro i _
    rw [inherit_eq hu (h.swap i a x)]
    exact mem_iInter.mp hv (m i x)
  obtain ⟨g, ⟨hg, hj⟩, hm⟩ := hc.character (fun _ hg x => (h.bounds hg.1 x).1)
    (fun _ hg a b => inherit_eq hg.1 (h.comm a b))
    (fun _ hg a b x => inherit_eq hg.1 (h.swap a b x)) e (fun _ hg => ⟨hg.1.1, h.unit_state hg.1⟩)
  refine ⟨g, hg, ?_, hm⟩
  have hj' : r*g e ≤ g (m a e) := mem_iInter.mp hj e
  simpa only [hg.1, mul_one, h.unit_state hg] using hj'

theorem pos (x : X) : 0 < R x := by
  obtain ⟨t, ht, hb⟩ := h.growth x
  have he := (hb e).1.trans (hb e).2
  rw [h.one, mul_one, mul_one] at he
  exact ht.trans_le he

/-- Normalized Cesàro sums of the shifts by powers telescope. -/
theorem attains (a : X) (p : ℕ → X)
    (ha : ∀ k x, R (m (p k) (m a x)) = R (m (p (k+1)) x))
    (r : ℝ) (hr : 0 < r) (hl : ∀ k, r^k ≤ R (p k)) :
    ∃ f ∈ C, r ≤ f a ∧ ∀ x y, f (m x y) = f x * f y := by
  apply h.eigen_above
  let B (k : ℕ) (x : X) := R (m (p k) x) / r^k
  let A (n : ℕ) (x : X) := ∑ k ∈ Finset.range n, B k x
  have mass (n : ℕ) : (n:ℝ) ≤ A n e := by
    have hb (k) : 1 ≤ B k e := by
      rw [show B k e = R (p k) / r^k by simp only [B, h.unit], one_le_div (pow_pos hr _)]
      exact hl k
    simpa [A] using Finset.sum_le_sum (s := Finset.range n) fun k _ => hb k
  have eqn (n : ℕ) (x) : r*A n x + r*B n x = A n (m a x) + r*B 0 x := by
    have hB (k) : B k (m a x) = r*B (k+1) x := by
      unfold B
      rw [ha, pow_succ, div_mul_eq_div_div, mul_div_cancel₀ _ hr.ne']
    induction n with
    | zero => simp [A]
    | succ n ih =>
      have step (z) : A (n+1) z = A n z + B n z := Finset.sum_range_succ _ _
      rw [step, step, hB, mul_add, ih]
      ring
  have approx (n : ℕ) :
      ∃ f ∈ C, ∀ (k : ℕ), k ≤ n → ∀ x, (k:ℝ)*(r*f x - f (m a x)) ≤ r*B 0 x := by
    let D := A (n+1) e
    have hd : 0 < D := (Nat.cast_pos.mpr (Nat.succ_pos n)).trans_le (mass _)
    let g (x) := A (n+1) x / D
    have hg : g ∈ C := by
      refine ⟨div_self hd.ne', fun x y z u v hv => ?_⟩
      simp only [g, ← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right hd,
        A, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro k _
      simp only [B, ← mul_div_assoc, ← add_div, div_le_div_iff_of_pos_right (pow_pos hr k)]
      exact hv _
    refine ⟨g, hg, fun k hk x => ?_⟩
    have hb (i) : 0 ≤ r * B i x :=
      (mul_pos hr (div_pos (h.pos _) (pow_pos hr i))).le
    by_cases hz : r*g x - g (m a x) ≤ 0
    · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hz).trans (hb 0)
    have hk' : (k:ℝ) ≤ D := (Nat.cast_le.mpr (hk.trans (Nat.le_succ n))).trans (mass (n+1))
    refine (mul_le_mul_of_nonneg_right hk' (le_of_not_ge hz)).trans ?_
    simp only [g, ← mul_div_assoc, ← sub_div, mul_div_cancel₀ _ hd.ne']
    linarith only [eqn (n+1) x, hb (n+1)]
  let E (j : ℕ × X) := {f : X → ℝ | (j.1:ℝ)*(r*f j.2 - f (m a j.2)) ≤ r*B 0 j.2}
  have he (j) : IsClosed (E j) := isClosed_le (by fun_prop) continuous_const
  have hf (s : Finset (ℕ × X)) : (C ∩ ⋂ j ∈ s, E j).Nonempty := by
    obtain ⟨f, hf, hq⟩ := approx (s.sup Prod.fst)
    exact ⟨f, hf, mem_iInter₂.mpr fun j hj => hq j.1 (Finset.le_sup hj) j.2⟩
  obtain ⟨f, hf, hu⟩ := h.compact_state.inter_iInter_nonempty E he hf
  refine ⟨f, hf, fun x => ?_⟩
  by_contra! hh
  obtain ⟨k, hk⟩ := exists_nat_gt (r*B 0 x / (r*f x - f (m a x)))
  exact ((div_lt_iff₀ (sub_pos.mpr hh)).mp hk).not_ge (mem_iInter.mp hu (k, x))

end Cost
end
end ZilberPink.Spectrum.Envelope
