import ZilberPink.Spectrum.Hadamard

/-!
# Symmetric averaging in complete Busemann spaces

For a finite version of the averaging argument in §A4 of OpenAI's *Adelic comparison for
tensors and Hodge filtrations*, index a family by its permutations.
In a sweep, replace each entry by the midpoint with a right translate,
once for every translation. Left translations commute with the sweep.
Any pair meets at one step, so the diameter decreases geometrically.
The sum of a jointly midpoint-convex function never increases.
-/

namespace ZilberPink.Spectrum.Curvature
open Filter
noncomputable section
variable {X : Type*} [MetricSpace X] (hb : Busemann X) (hi : Along X)

private def mid (x y : X) := (hi x y (1/2) (by norm_num) (by norm_num)).choose

private theorem mid_splits (x y : X) : Splits (1/2) x y (mid hi x y) :=
  (hi x y (1/2) (by norm_num) (by norm_num)).choose_spec

private theorem mid_const (x : X) : mid hi x x = x :=
  dist_eq_zero.mp (by rw [(mid_splits hi x x).2, dist_self, mul_zero])

include hb in
private theorem mid_le (x y u v : X) :
    dist (mid hi x y) (mid hi u v) ≤ (dist x u + dist y v)/2 := by
  have h := hb _ (by norm_num) (by norm_num) _ _ _ _ _ _ (mid_splits hi x y) (mid_splits hi u v)
  linarith only [h]

include hb in
private theorem mid_swap (x y : X) : mid hi x y = mid hi y x := by
  have h := mid_splits hi y x
  have hr : Splits (1/2) x y (mid hi y x) := by
    rw [Splits, dist_comm x, dist_comm (mid hi y x) y, dist_comm x y, h.1, h.2]
    norm_num
  apply dist_le_zero.mp
  simpa using hb _ (by norm_num) (by norm_num) _ _ _ _ _ _ (mid_splits hi x y) hr

section Group
variable {G : Type*} [Group G]

private def sweep : List G → (G → X) → G → X
  | [], a => a
  | t::l, a => fun i => mid hi (sweep l a i) (sweep l a (i*t))

private theorem sweep_shift (l : List G) (a : G → X) (t i : G) :
    sweep hi l (fun j => a (t*j)) i = sweep hi l a (t*i) := by
  induction l generalizing i with
  | nil => rfl
  | cons u l ih => simp only [sweep, ih, mul_assoc]

include hb in
private theorem sweep_radius (l : List G) (a : G → X) (p : X) {D : ℝ}
    (h : ∀ i, dist p (a i) ≤ D) (i : G) : dist p (sweep hi l a i) ≤ D := by
  induction l generalizing i with
  | nil => exact h i
  | cons t l ih =>
    rw [sweep, ← mid_const hi p]
    exact (mid_le hb hi _ _ _ _).trans (by linarith only [ih i, ih (i*t)])

include hb in
private theorem sweep_diameter (l : List G) (a : G → X) {D : ℝ}
    (h : ∀ i j, dist (a i) (a j) ≤ D) (i j : G) :
    dist (sweep hi l a i) (sweep hi l a j) ≤ D ∧ (i⁻¹*j ∈ l →
      dist (sweep hi l a i) (sweep hi l a j) ≤ (1 - (1/2:ℝ)^l.length) * D) := by
  induction l generalizing i j with
  | nil => exact ⟨h i j, by simp⟩
  | cons t l ih =>
    let b := sweep hi l a
    have he := mid_le hb hi (b i) (b (i*t)) (b j) (b (j*t))
    have hd := (ih (i*t) (j*t)).1
    refine ⟨he.trans (by linarith only [(ih i j).1, hd]), fun ht => ?_⟩
    simp only [List.length_cons, pow_succ]
    rcases List.mem_cons.mp ht with heq | ht
    · have he' : i*t = j := by rw [← heq, mul_inv_cancel_left]
      change dist (mid hi (b i) (b (i*t))) (mid hi (b j) (b (j*t))) ≤ _
      rw [mid_swap hb hi (b i), he']
      refine (mid_le hb hi _ _ _ _).trans ?_
      rw [dist_self, zero_add]
      have hD : 0 ≤ D := dist_nonneg.trans (h i j)
      have hp : (1/2:ℝ)^l.length * D ≤ D :=
        mul_le_of_le_one_left hD (pow_le_one₀ (by norm_num) (by norm_num))
      linarith only [(ih i (j*t)).1, hp]
    exact he.trans (by linarith only [(ih i j).2 ht, hd])

variable [Fintype G]

private def run (a : G → X) : ℕ → G → X
  | 0 => a
  | n+1 => sweep hi Finset.univ.toList (run a n)

private theorem run_shift (a : G → X) (t : G) (n : ℕ) :
    run hi (fun j => a (t*j)) n = fun i => run hi a n (t*i) := by
  induction n with
  | zero => rfl
  | succ n ih => funext i; rw [run, ih, sweep_shift, run]

include hb in
private theorem run_limit [CompleteSpace X] (a : G → X) :
    ∃ z : X, ∀ i, Tendsto (fun n => run hi a n i) atTop (nhds z) := by
  let l := (Finset.univ : Finset G).toList
  let r := 1 - (1/2:ℝ)^l.length
  have hr : 0 ≤ r := sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have hr' : r < 1 := sub_lt_self _ (by positivity)
  obtain ⟨D,hD⟩ := Finite.exists_le (fun p : G × G => dist (a p.1) (a p.2))
  have he (n : ℕ) (i j : G) : dist (run hi a n i) (run hi a n j) ≤ D*r^n := by
    induction n generalizing i j with
    | zero => simpa [run] using hD (i,j)
    | succ n ih =>
      have h := (sweep_diameter hb hi l (run hi a n) ih i j).2 (by simp [l])
      exact h.trans_eq (by rw [pow_succ]; ring)
  have hc : CauchySeq (fun n => run hi a n 1) :=
    cauchySeq_of_le_geometric r D hr' fun n => sweep_radius hb hi l _ _ (he n 1) 1
  obtain ⟨z,hz⟩ := cauchySeq_tendsto_of_complete hc
  have hl : Tendsto (fun n => D*r^n) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul D
  refine ⟨z, fun i => tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  have hh : Tendsto (fun n => D*r^n + dist (run hi a n 1) z) atTop (nhds 0) := by
    simpa using hl.add (tendsto_iff_dist_tendsto_zero.mp hz)
  exact squeeze_zero (fun _ => dist_nonneg) (fun n => (dist_triangle _ (run hi a n 1) _).trans
    (add_le_add_left (he n i 1) _)) hh

variable {β : Type*} (P : (β → X) → ℝ)
  (hP : ∀ x y z : β → X, (∀ i, Splits (1/2) (x i) (y i) (z i)) → P z ≤ (P x + P y)/2)

include hP in
private theorem sweep_sum (l : List G) (a : β → G → X) :
    ∑ i, P (fun j => sweep hi l (a j) i) ≤ ∑ i, P (fun j => a j i) := by
  induction l with
  | nil => exact le_rfl
  | cons t l ih =>
    let b i j := sweep hi l (a j) i
    refine le_trans ?_ ih
    calc
      _ ≤ ∑ i, (P (b i) + P (b (i*t)))/2 := Finset.sum_le_sum fun i _ =>
        hP _ _ _ (fun j => mid_splits hi (b i j) (b (i*t) j))
      _ = ∑ i, P (b i) := by
        have he : (∑ i, P (b (i*t))) = ∑ i, P (b i) := Equiv.sum_comp (Equiv.mulRight t) (fun i => P (b i))
        rw [← Finset.sum_div, Finset.sum_add_distrib, he, add_self_div_two]

include hP in
private theorem run_sum (a : β → G → X) (n : ℕ) :
    ∑ i, P (fun j => run hi (a j) n i) ≤ ∑ i, P (fun j => a j i) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact (sweep_sum hi P hP Finset.univ.toList (fun j => run hi (a j) n)).trans ih

end Group

variable [CompleteSpace X] {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

private def orbit (a : α → X) (p : Equiv.Perm α) := a (p (Classical.arbitrary α))

/-- Common limit of the midpoint sweeps of the permutation orbit. -/
def average (a : α → X) : X := (run_limit hb hi (orbit a)).choose

private theorem average_limit (a : α → X) (i : Equiv.Perm α) :
    Tendsto (fun n => run hi (orbit a) n i) atTop (nhds (average hb hi a)) :=
  (run_limit hb hi (orbit a)).choose_spec i

theorem average_perm (a : α → X) (p : Equiv.Perm α) : average hb hi (a ∘ p) = average hb hi a := by
  have h := average_limit hb hi (a ∘ p) 1
  have he : orbit (a ∘ p) = fun j => orbit a (p*j) := rfl
  simp only [he, run_shift, mul_one] at h
  exact tendsto_nhds_unique h (average_limit hb hi a p)

omit [Nonempty α] in
private theorem sum_orbit (f : α → ℝ) (i : α) :
    (∑ p : Equiv.Perm α, f (p i)) * Fintype.card α = Fintype.card (Equiv.Perm α) * ∑ j, f j := by
  have he (j : α) : (∑ p : Equiv.Perm α, f (p j)) = ∑ p : Equiv.Perm α, f (p i) := by
    simpa using Equiv.sum_comp (Equiv.mulRight (Equiv.swap i j)) (fun p => f (p i))
  calc
    _ = ∑ j, ∑ p : Equiv.Perm α, f (p j) := by simp only [he, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Equiv.sum_comp, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- All slots use the same sweeps. This gives Jensen's inequality
for continuous functions jointly convex at midpoints. -/
theorem average_le {β : Type*} (P : (β → X) → ℝ) (hc : Continuous P)
    (hP : ∀ x y z : β → X, (∀ i, Splits (1/2) (x i) (y i) (z i)) → P z ≤ (P x + P y)/2)
    (a : α → β → X) :
    P (fun j => average hb hi (fun i => a i j)) ≤ (∑ i, P (a i)) / Fintype.card α := by
  let b j := orbit (fun i => a i j)
  let x j := average hb hi (fun i => a i j)
  have ht (p : Equiv.Perm α) : Tendsto (fun n => P (fun j => run hi (b j) n p)) atTop (nhds (P x)) :=
    (hc.tendsto x).comp (tendsto_pi_nhds.mpr (fun j => average_limit hb hi _ p))
  have hh := le_of_tendsto (tendsto_finsetSum Finset.univ (fun p _ => ht p))
    (Eventually.of_forall fun n => run_sum hi P hP b n)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hh
  have hz := mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (Fintype.card α))
  change Fintype.card (Equiv.Perm α) * P x * Fintype.card α ≤
    (∑ p : Equiv.Perm α, P (a (p (Classical.arbitrary α)))) * Fintype.card α at hz
  rw [sum_orbit (fun i => P (a i)), mul_assoc] at hz
  exact (le_div_iff₀ (by positivity)).mpr (le_of_mul_le_mul_left hz (by positivity))

theorem average_dist (a b : α → X) :
    dist (average hb hi a) (average hb hi b) ≤ (∑ i, dist (a i) (b i)) / Fintype.card α := by
  let P (x : Bool → X) := dist (x true) (x false)
  have hP (x y z : Bool → X) (h : ∀ i, Splits (1/2) (x i) (y i) (z i)) :
      P z ≤ (P x + P y)/2 := by
    have hh := hb _ (by norm_num) (by norm_num) _ _ _ _ _ _ (h true) (h false)
    unfold P
    linarith only [hh]
  exact average_le hb hi P ((continuous_apply _).dist (continuous_apply _)) hP
    (fun i j => if j then a i else b i)

@[simp] theorem average_const (c : X) : average hb hi (fun _ : α => c) = c := by
  have h (n : ℕ) (p : Equiv.Perm α) : run hi (orbit (fun _ : α => c)) n p = c := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih =>
      apply Eq.symm
      apply dist_le_zero.mp
      exact sweep_radius hb hi Finset.univ.toList _ c (fun q => by rw [ih, dist_self]) p
  have he := average_limit hb hi (fun _ : α => c) 1
  simp only [h] at he
  exact tendsto_nhds_unique he tendsto_const_nhds

end
end ZilberPink.Spectrum.Curvature

/-!
## Averaging finite configurations

The movement bound supplies continuity. Joint price convexity then
applies to the same finite average in every slot, as in §A4 of
OpenAI's *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum
open Curvature Filter
noncomputable section
variable {mode : OrderKind}
variable {X : Type*} [MetricSpace X] {ι : Type} [Fintype ι]

theorem Curvature.continuous_price (P : (ι → X) → ℝ) (B : ι → ℝ)
    (h : ∀ x y, |P x - P y| ≤ ∑ i, dist (x i) (y i) * B i) : Continuous P := by
  refine continuous_iff_continuousAt.mpr fun y => tendsto_iff_dist_tendsto_zero.mpr ?_
  have hc : Continuous (fun x : ι → X => ∑ i, dist (x i) (y i) * B i) :=
    continuous_finsetSum _ fun i _ => ((continuous_apply i).dist continuous_const).mul continuous_const
  have ht := hc.tendsto y
  simp only [dist_self, zero_mul, Finset.sum_const_zero] at ht
  exact squeeze_zero (fun _ => dist_nonneg) (fun x => h x y) ht

variable [DecidableEq ι] [Nontrivial ι] {K : Type*} [Field K] [NumberField K]
  {W : Config X → ℝ} (F : SpectralFamily K mode W) (hW : ∀ C, 0 ≤ W C)
  (hd : ∀ a b, W (Config.pair a b) = dist a b)
include hW hd

theorem SpectralFamily.continuous_price (x : Tensor ι K) :
    Continuous (fun p : ι → X => F.prices (Config.of p) x) := by
  refine Quotient.inductionOn x fun A => ?_
  refine Curvature.continuous_price _ (fun i => Real.log (Fintype.card (A.site i))) fun p q => ?_
  simpa only [hd] using F.transport hW A p q

theorem SpectralFamily.average_price [CompleteSpace X] (hi : Along X)
    {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α] (x : Tensor ι K) (p : α → ι → X) :
    F.prices (Config.of (fun j => average (F.busemann hW hd) hi (fun i => p i j))) x ≤
      (∑ i, F.prices (Config.of (p i)) x) / Fintype.card α := by
  refine average_le _ hi _ (F.continuous_price hW hd x) ?_ p
  intro a b c h
  have he := F.joint_convex hW (1/2) (by norm_num) (by norm_num) x a b c
    (fun i => by simpa only [hd] using (h i).1) (fun i => by simpa only [hd] using (h i).2)
  linarith only [he]

end
end ZilberPink.Spectrum
