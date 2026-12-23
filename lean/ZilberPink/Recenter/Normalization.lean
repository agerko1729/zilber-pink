import ZilberPink.Recenter.Pade
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Normalizing a spanning jet by rational equations
-/

/-!
## A square system for normalizing a projective jet

The unknowns are the nonconstant coefficients of a scalar multiplier.
Each rational row imposes one vector equation. We build independent
columns from the highest order down, perturbing one entry at a time.
This works even when the first independent coefficients are far apart.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter.Normalize

open Matrix Filter
open scoped Topology
noncomputable section

variable {r h : ℕ} (A : Fin h → ℕ → ℚ) (c : ℕ → Vec r)

/-- Rows are read backwards from order `h*r`. -/
def column (n : ℕ) : Vec (h*r) := fun a =>
  Pade.conv (fun i => (A (finProdFinEquiv.symm a).1 i : ℂ))
    (fun i => c i (finProdFinEquiv.symm a).2) n

/-- Column `j` acts on the coefficient of order `h*r-j`. -/
def system : Mat (h*r) := fun a j => column A c j a

private def spike (b : Fin h) : Vec r →ₗ[ℂ] Vec (h*r) where
  toFun v a := if (finProdFinEquiv.symm a).1 = b then v (finProdFinEquiv.symm a).2 else 0
  map_add' x y := by ext i; simp only [Pi.add_apply]; split <;> simp
  map_smul' t x := by ext i; simp only [Pi.smul_apply]; split <;> simp

private theorem spike_apply (b u : Fin h) (v : Vec r) (i : Fin r) :
    spike b v (finProdFinEquiv (u, i)) = if u = b then v i else 0 := by
  change (if (finProdFinEquiv.symm (finProdFinEquiv (u, i))).1 = b
    then v (finProdFinEquiv.symm (finProdFinEquiv (u, i))).2 else 0) = _
  rw [Equiv.symm_apply_apply]

private theorem spike_independent {v : Vec r} (hv : v ≠ 0) :
    LinearIndependent ℂ (fun b : Fin h => spike b v) := by
  obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
    by_contra! he
    exact hv (funext he)
  apply Fintype.linearIndependent_iff.mpr
  intro f hf b
  have he := congrFun hf (finProdFinEquiv (b, i))
  simpa [Finset.sum_apply, spike_apply, hi] using he

private theorem eq_top_of_spikes (U : Submodule ℂ (Vec (h*r)))
    (hu : ∀ b v, spike b v ∈ U) : U = ⊤ := by
  refine top_unique fun v _ => ?_
  have he : ∑ b : Fin h, spike b (fun i => v (finProdFinEquiv (b, i))) = v := by
    ext a
    obtain ⟨⟨u, i⟩, rfl⟩ := finProdFinEquiv.surjective a
    simp [Finset.sum_apply, spike_apply]
  rw [← he]
  exact U.sum_mem (fun b _ => hu b _)

private def shift (b : Fin h) (k : ℕ) (t : ℚ) : Fin h → ℕ → ℚ :=
  fun u i => A u i + if u = b ∧ i = k then t else 0

private theorem column_shift (b : Fin h) (k n : ℕ) (t : ℚ) :
    column (shift A b k t) c n = column A c n +
      (t:ℂ) • (if k ≤ n then spike b (c (n-k)) else 0) := by
  ext a
  obtain ⟨⟨u, i⟩, rfl⟩ := finProdFinEquiv.surjective a
  by_cases he : u = b
  · by_cases hk : k ≤ n <;>
      simp [column, Pade.conv, shift, he, hk, spike_apply, apply_ite (fun t : ℚ => (t:ℂ)), add_mul, Finset.sum_add_distrib]
  · by_cases hk : k ≤ n <;> simp [column, shift, he, hk, spike_apply]

private theorem perturb {n : ℕ} (hi : LinearIndependent ℂ (fun j : Fin n => column A c j))
    (b : Fin h) (k : ℕ) :
    ∃ t : ℚ, t ≠ 0 ∧ LinearIndependent ℂ (fun j : Fin n => column (shift A b k t) c j) := by
  let f (t : ℂ) (j : Fin n) :=
    column A c j + t • (if k ≤ j.val then spike b (c (j.val-k)) else 0)
  have hc : Continuous f := by unfold f; fun_prop
  have hf : LinearIndependent ℂ (f 0) := by simpa [f] using hi
  have hg := (hc.tendsto 0).eventually hf.eventually
  have ht : Tendsto (fun i : ℕ => (1:ℂ)/(i+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨i, he⟩ := (ht.eventually hg).exists
  refine ⟨1/(i+1), by positivity, ?_⟩
  simpa only [column_shift, Rat.cast_div, Rat.cast_one, Rat.cast_add, Rat.cast_natCast] using he

private def space (n : ℕ) := Submodule.span ℂ (Set.range (fun j : Fin n => column A c j))

private theorem last_mem {n : ℕ} (hi : LinearIndependent ℂ (fun j : Fin n => column A c j))
    (he : ¬ LinearIndependent ℂ (fun j : Fin (n+1) => column A c j)) :
    column A c n ∈ space A c n := by
  by_contra hn
  apply he
  rw [← Fin.snoc_init_self (fun j : Fin (n+1) => column A c j), linearIndependent_finSnoc]
  exact ⟨hi, hn⟩

private theorem contains_spikes {n : ℕ}
    (he : ∀ B : Fin h → ℕ → ℚ, ¬ LinearIndependent ℂ (fun j : Fin (n+1) => column B c j))
    (hi : LinearIndependent ℂ (fun j : Fin n => column A c j)) (b : Fin h) :
    ∀ k ≤ n, spike b (c k) ∈ space A c n := by
  let U := space A c n
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    obtain ⟨t, ht, hB⟩ := perturb A c hi b (n-k)
    let B := shift A b (n-k) t
    have hs : space B c n ≤ U := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      change column B c j ∈ U
      rw [show B = shift A b (n-k) t from rfl, column_shift]
      refine U.add_mem (Submodule.subset_span ⟨j, rfl⟩) (U.smul_mem _ ?_)
      split
      · exact ih _ (by have := j.isLt; omega) (by omega)
      · exact U.zero_mem
    have hm := U.sub_mem (hs (last_mem B c hB (he B))) (last_mem A c hi (he A))
    rw [show B = shift A b (n-k) t from rfl, column_shift, add_sub_cancel_left,
      if_pos (Nat.sub_le _ _), Nat.sub_sub_self hk] at hm
    exact (U.smul_mem_iff (by exact_mod_cast ht : (t:ℂ) ≠ 0)).mp hm

private theorem independent_prefix (hc : c 0 ≠ 0)
    (hs : Submodule.span ℂ (c '' Set.Iic h) = ⊤) :
    ∀ n ≤ h*r, ∃ B : Fin h → ℕ → ℚ, LinearIndependent ℂ (fun j : Fin n => column B c j) := by
  intro n
  induction n with
  | zero => exact fun _ => ⟨0, linearIndependent_empty_type⟩
  | succ n ih =>
    intro hn
    obtain ⟨B, hi⟩ := ih (by omega)
    by_contra! he
    let U := space B c n
    have hd : Module.finrank ℂ U = n := by
      simpa [U, space] using finrank_span_eq_card hi
    have hu := contains_spikes B c he hi
    by_cases hm : h ≤ n
    · have heq : U = ⊤ := by
        apply eq_top_of_spikes
        intro b v
        have ht : Submodule.span ℂ (c '' Set.Iic h) ≤ U.comap (spike b) := by
          apply Submodule.span_le.mpr
          rintro _ ⟨k, hk, rfl⟩
          exact hu b k (le_trans hk hm)
        rw [hs] at ht
        exact ht (Submodule.mem_top : v ∈ ⊤)
      rw [heq, finrank_top] at hd
      simp at hd
      omega
    · have ht : Submodule.span ℂ (Set.range (fun b : Fin h => spike b (c 0))) ≤ U := by
        apply Submodule.span_le.mpr
        rintro _ ⟨b, rfl⟩
        exact hu b 0 (Nat.zero_le _)
      have hl := Submodule.finrank_mono ht
      rw [finrank_span_eq_card (spike_independent hc), Fintype.card_fin, hd] at hl
      exact hm hl

/-- The order bound need only reach a spanning set of coefficients.
There is no condition on the intervening orders. -/
theorem exists_system (hc : c 0 ≠ 0) (hs : Submodule.span ℂ (c '' Set.Iic h) = ⊤) :
    ∃ A : Fin h → ℕ → ℚ, (system A c).det ≠ 0 := by
  obtain ⟨A, hi⟩ := independent_prefix c hc hs _ le_rfl
  exact ⟨A, ((isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp hi)).ne_zero⟩

end
end ZilberPink.Coordinates.FlagJets.Recenter.Normalize

/-!
## Normalized coefficients and projective covariance

The scalar multiplier is determined through order `h*r` by its
constant term and the vector equations. Under a projective change
of lift, the normalized coefficients all transform by the same
linear map and the same scalar.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter.Normalize

open Matrix Finset
open Pade (conv)
noncomputable section

variable {r h : ℕ} (A : Fin h → ℕ → ℚ) (c : ℕ → Vec r)
variable (u v w : ℕ → ℂ)

private theorem mk_conv : PowerSeries.mk (conv u v) = PowerSeries.mk u * PowerSeries.mk v := by
  ext n
  simp only [PowerSeries.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk, PowerSeries.coeff_mk, conv]

private theorem conv_assoc : conv u (conv v w) = conv (conv u v) w := by
  have he : PowerSeries.mk (conv u (conv v w)) = PowerSeries.mk (conv (conv u v) w) := by
    simp only [mk_conv, mul_assoc]
  funext n
  simpa only [PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff n) he

private theorem conv_comm : conv u v = conv v u := by
  have he : PowerSeries.mk (conv u v) = PowerSeries.mk (conv v u) := by rw [mk_conv, mk_conv, mul_comm]
  funext n
  simpa only [PowerSeries.coeff_mk] using congrArg (PowerSeries.coeff n) he

def multiply (b : ℕ → ℂ) (d : ℕ → Vec r) (n : ℕ) : Vec r :=
  fun i => conv b (fun m => d m i) n

theorem multiply_eq_sum (n : ℕ) : multiply u c n = ∑ i ∈ range (n+1), u i • c (n-i) := by
  ext j
  simp only [multiply, conv, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem multiply_assoc : multiply u (multiply v c) = multiply (conv u v) c := by
  ext n i
  exact congrFun (conv_assoc u v (fun m => c m i)) n

theorem multiply_linear {s : ℕ} (T : Matrix (Fin s) (Fin r) ℂ) (n : ℕ) :
    multiply u (fun m => T *ᵥ c m) n = T *ᵥ multiply u c n := by
  rw [multiply_eq_sum, multiply_eq_sum]
  simp only [mulVec_sum, mulVec_smul]

private theorem column_multiply (n : ℕ) :
    column A (multiply u c) n = ∑ i ∈ range (n+1), u (n-i) • column A c i := by
  ext a
  let f := fun i => (A (finProdFinEquiv.symm a).1 i : ℂ)
  let g := fun i => c i (finProdFinEquiv.symm a).2
  change conv f (conv u g) n = _
  rw [conv_comm u g, conv_assoc, conv]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  exact sum_congr rfl (fun _ _ => mul_comm _ _)

private theorem equation :
    column A (multiply u c) (h*r) =
      system A c *ᵥ (fun j => u (h*r-j.val)) + u 0 • column A c (h*r) := by
  rw [column_multiply, sum_range_succ, Nat.sub_self, ← Fin.sum_univ_eq_sum_range]
  congr 1
  ext a
  simp [Finset.sum_apply, mulVec, dotProduct, system, mul_comm]

def solution : Vec (h*r) := (system A c)⁻¹ *ᵥ (-column A c (h*r))

private def extend {N : ℕ} (z : ℂ) (s : Vec N) (n : ℕ) :=
  if n = 0 then z else if hk : N-n < N ∧ n ≤ N then s ⟨N-n, hk.1⟩ else 0

private theorem extend_pos {N : ℕ} (z : ℂ) (s : Vec N) (j : Fin N) :
    extend z s (N-j.val) = s j := by
  have := j.isLt
  simp [extend, show N-j.val ≠ 0 by omega, Nat.sub_sub_self j.isLt.le]

/-- Only coefficients up to order `h*r` are used. -/
def weight : ℕ → ℂ := extend 1 (solution A c)

def jet : ℕ → Vec r := multiply (weight A c) c

def frame (p : Fin r → ℕ) : Mat r := fun i j => jet A c (p j) i

@[simp] theorem weight_zero : weight A c 0 = 1 := by simp [weight, extend]

theorem weight_tail (n : ℕ) (hn : h*r < n) : weight A c n = 0 := by
  simp [weight, extend, show n ≠ 0 by omega, hn.not_ge]

theorem weight_pos (j : Fin (h*r)) : weight A c (h*r-j.val) = solution A c j :=
  extend_pos _ _ j

variable {A c}

theorem fits (hc : (system A c).det ≠ 0) : column A (jet A c) (h*r) = 0 := by
  rw [jet, equation, weight_zero, one_smul]
  have he : (fun j : Fin (h*r) => weight A c (h*r-j.val)) = solution A c := funext (weight_pos A c)
  rw [he, solution, mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hc), one_mulVec,
    neg_add_cancel]

variable {u v}

theorem unique_weight (hc : (system A c).det ≠ 0) (hu : column A (multiply u c) (h*r) = 0) :
    ∀ n ≤ h*r, u n = u 0 * weight A c n := by
  rw [equation, add_eq_zero_iff_eq_neg, ← smul_neg] at hu
  have he := congrArg (system A c)⁻¹.mulVec hu
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hc), one_mulVec, mulVec_smul] at he
  intro n hn
  by_cases h₀ : n = 0
  · simp [h₀]
  let j : Fin (h*r) := ⟨h*r-n, by omega⟩
  have hj : h*r-j.val = n := Nat.sub_sub_self hn
  rw [← hj, weight_pos]
  exact congrFun he j

theorem unique_jet (hc : (system A c).det ≠ 0) (hu : column A (multiply u c) (h*r) = 0)
    (n : ℕ) (hn : n ≤ h*r) : multiply u c n = u 0 • jet A c n := by
  rw [jet, multiply_eq_sum, multiply_eq_sum, smul_sum]
  apply sum_congr rfl
  intro i hi
  rw [unique_weight hc hu i (by rw [mem_range] at hi; omega), smul_smul]

private theorem column_zero_iff (n : ℕ) : column A c n = 0 ↔
    ∀ a, multiply (fun i => (A a i : ℂ)) c n = 0 := by
  constructor
  · intro hc a
    ext i
    simpa only [column, Equiv.symm_apply_apply, multiply, Pi.zero_apply] using
      congrFun hc (finProdFinEquiv (a, i))
  · intro hc
    ext i
    exact congrFun (hc (finProdFinEquiv.symm i).1) (finProdFinEquiv.symm i).2

theorem multiply_congr {n : ℕ} {d : ℕ → Vec r} (he : ∀ i ≤ n, c i = d i) :
    multiply u c n = multiply u d n := by
  rw [multiply_eq_sum, multiply_eq_sum]
  exact sum_congr rfl fun i _ => congrArg (u i • ·) (he _ (Nat.sub_le _ _))

private theorem conv_cancel {b : ℕ → ℂ} (hb : b 0 ≠ 0) {N : ℕ}
    (hu : ∀ n ≤ N, conv u b n = 0) : ∀ n ≤ N, u n = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hz := hu n hn
    rw [conv, sum_range_succ, Nat.sub_self, sum_eq_zero, zero_add] at hz
    · exact (mul_eq_zero.mp hz).resolve_right hb
    intro k hk
    rw [mem_range] at hk
    rw [ih _ hk (by omega), zero_mul]

variable {b : ℕ → ℂ} {T : Mat r} {d : ℕ → Vec r}

private theorem change_multiplier (he : ∀ i ≤ h*r, d i = T *ᵥ multiply b c i)
    (n : ℕ) (hn : n ≤ h*r) : multiply u d n = T *ᵥ multiply (conv u b) c n := by
  rw [multiply_congr (fun i hi => he i (hi.trans hn)), multiply_linear, multiply_assoc]

private theorem change_equation (hT : T.det ≠ 0) (he : ∀ i ≤ h*r, d i = T *ᵥ multiply b c i)
    (hu : column A (multiply u d) (h*r) = 0) : column A (multiply (conv u b) c) (h*r) = 0 := by
  apply (column_zero_iff _).mpr
  intro a
  have hh := (column_zero_iff _).mp hu a
  rw [multiply_congr (change_multiplier he), multiply_linear] at hh
  have hv := congrArg T⁻¹.mulVec hh
  simpa only [mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hT), one_mulVec, mulVec_zero] using hv

/-- Changing a lift by a unit and a constant isomorphism preserves the open
set where the multiplier equations have a unique solution. -/
theorem change_system (hc : (system A c).det ≠ 0) (hT : T.det ≠ 0) (hb : b 0 ≠ 0)
    (he : ∀ i ≤ h*r, d i = T *ᵥ multiply b c i) : (system A d).det ≠ 0 := by
  intro hd
  obtain ⟨s, hs, hz⟩ := exists_mulVec_eq_zero_iff.mpr hd
  let u := extend 0 s
  have h₀ : u 0 = 0 := by simp [u, extend]
  have hu : column A (multiply u d) (h*r) = 0 := by
    rw [equation, h₀, zero_smul, add_zero, show (fun j : Fin (h*r) => u (h*r-j.val)) = s
      from funext (extend_pos _ s), hz]
  have hv := unique_weight hc (change_equation hT he hu)
  simp only [Pade.conv_zero, h₀, zero_mul] at hv
  apply hs
  ext j
  exact (extend_pos 0 s j).symm.trans (conv_cancel hb hv _ (Nat.sub_le _ _))

theorem change_jet (hc : (system A c).det ≠ 0) (hT : T.det ≠ 0) (hb : b 0 ≠ 0)
    (he : ∀ i ≤ h*r, d i = T *ᵥ multiply b c i) (n : ℕ) (hn : n ≤ h*r) :
    jet A d n = b 0 • (T *ᵥ jet A c n) := by
  have hd := change_system hc hT hb he
  have hv := unique_jet hc (change_equation hT he (fits hd)) n hn
  rw [jet, change_multiplier he n hn, hv, Pade.conv_zero, weight_zero, one_mul, mulVec_smul]

theorem change_frame (hc : (system A c).det ≠ 0) (hT : T.det ≠ 0) (hb : b 0 ≠ 0)
    (he : ∀ i ≤ h*r, d i = T *ᵥ multiply b c i) {p : Fin r → ℕ} (hp : ∀ i, p i ≤ h*r) :
    frame A d p = b 0 • (T * frame A c p) := by
  ext i j
  exact congrFun (change_jet hc hT hb he (p j) (hp j)) i

/-- The multiplier is triangular with ones on the diagonal. Thus
it preserves the span up to every order. -/
theorem span_jet (A : Fin h → ℕ → ℚ) (c : ℕ → Vec r) (m : ℕ) :
    Submodule.span ℂ (jet A c '' Set.Iic m) = Submodule.span ℂ (c '' Set.Iic m) := by
  let U := Submodule.span ℂ (jet A c '' Set.Iic m)
  let W := Submodule.span ℂ (c '' Set.Iic m)
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨n, hn, rfl⟩
    rw [jet, multiply_eq_sum]
    exact W.sum_mem fun i _ => W.smul_mem _ (Submodule.subset_span ⟨_, (Nat.sub_le _ _).trans hn, rfl⟩)
  apply Submodule.span_le.mpr
  rintro _ ⟨n, hn, rfl⟩
  change c n ∈ U
  change n ≤ m at hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hv : jet A c n ∈ U := Submodule.subset_span ⟨n, hn, rfl⟩
    rw [jet, multiply_eq_sum, sum_range_succ', Nat.sub_zero, weight_zero, one_smul] at hv
    have hh : ∑ i ∈ range n, weight A c (i+1) • c (n-(i+1)) ∈ U := by
      apply U.sum_mem
      intro i hi
      rw [mem_range] at hi
      exact U.smul_mem _ (ih _ (by omega) (by omega))
    simpa only [add_sub_cancel_left] using U.sub_mem hv hh

private theorem independent_columns {f : ℕ → Vec r} {m : ℕ}
    (hs : Submodule.span ℂ (f '' Set.Iic m) = ⊤) :
    ∃ p : Fin r → ℕ, (∀ i, p i ≤ m) ∧ LinearIndependent ℂ (fun i => f (p i)) := by
  classical
  obtain ⟨s, ht, he, hi⟩ := exists_linearIndependent ℂ (f '' Set.Iic m)
  letI := hi.finite
  letI := Fintype.ofFinite s
  have hr : Fintype.card s = r := by
    rw [← finrank_span_eq_card hi, Subtype.range_val, he, hs, finrank_top]
    simp
  let e := (Fintype.equivFinOfCardEq hr).symm
  choose p hp he using fun i => ht (e i).property
  refine ⟨p, hp, ?_⟩
  simp only [he]
  exact hi.comp e e.injective

/-- The system uses orders through `h*r`, but the frame can be
selected using only the original spanning orders. -/
theorem exists_frame (hc : c 0 ≠ 0) (hs : Submodule.span ℂ (c '' Set.Iic h) = ⊤) :
    ∃ (A : Fin h → ℕ → ℚ) (p : Fin r → ℕ),
      (system A c).det ≠ 0 ∧ (∀ i, p i ≤ h*r) ∧ (frame A c p).det ≠ 0 := by
  obtain ⟨A, hA⟩ := exists_system c hc hs
  obtain ⟨p, hp, hi⟩ := independent_columns ((span_jet A c h).trans hs)
  refine ⟨A, p, hA, fun i => (hp i).trans ?_, ?_⟩
  · exact Nat.le_mul_of_pos_right h (by have := i.isLt; omega)
  · exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp hi)).ne_zero

end
end ZilberPink.Coordinates.FlagJets.Recenter.Normalize
