import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.Localization.Integer
import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
import Mathlib.Tactic.Ring
import ZilberPink.Spectrum.Blocked

/-!
# Integral tables for a bounded range of tensor powers

Clear a common denominator for all entries of all restriction
matrices. Multilinearity contributes one such factor per leg.
-/

namespace ZilberPink.Spectrum.Raw
open scoped NumberField nonZeroDivisors
open private eval_left from ZilberPink.Spectrum.Restriction
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

private theorem diagonal_table {A B : Raw ι K} {c : ℕ} (h : A.Restr ((diagonal c).times B)) :
    ∃ m : Fin c → ∀ i, A.site i → B.site i → K,
      ∀ x, A.val x = ∑ j, B.eval (fun i t => m j i (x i) t) := by
  obtain ⟨M, hM⟩ := h
  refine ⟨fun j i x y => M i x (j, y), fun x => ?_⟩
  rw [hM]
  change ((diagonal c).times B).eval (fun i => M i (x i)) = _
  rw [eval_left]
  classical
  change ∑ y : ι → Fin c, (∑ j, if (fun _ => j) = y then (1 : K) else 0) *
    B.eval (fun i t => M i (x i) (y i, t)) = _
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp

private theorem clear_table [NumberField K] {X : Type*} [Fintype X] (v : X → K) :
    ∃ D : ℕ, 0 < D ∧ ∀ x, ∃ a : 𝓞 K, (a : K) = (D : K) * v x := by
  obtain ⟨⟨_, m, hm, rfl⟩, h⟩ := IsLocalization.exist_integer_multiples
    (Algebra.algebraMapSubmonoid (𝓞 K) ℤ⁰) Finset.univ v
  have hp : 0 < m ^ 2 := sq_pos_of_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp hm)
  have he : ((m ^ 2).toNat : K) = (m : K) ^ 2 := by exact_mod_cast Int.toNat_of_nonneg hp.le
  refine ⟨(m ^ 2).toNat, by omega, fun x => ?_⟩
  obtain ⟨a, ha⟩ := h x (Finset.mem_univ _)
  have hv : (a : K) = (m : K) * v x := by simpa [Algebra.smul_def] using ha
  refine ⟨(m : 𝓞 K) * a, ?_⟩
  rw [he, pow_two, mul_assoc, ← hv]
  rfl

private theorem eval_scale (B : Raw ι K) (w : ∀ i, B.site i → K) (s : K) :
    B.eval (fun i t => s * w i t) = s ^ Fintype.card ι * B.eval w := by
  simp only [eval, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, mul_assoc, Finset.mul_sum]

theorem block_table [NumberField K] (A B : Raw ι K) (d b : ℕ) (c : ℕ → ℕ)
    (h : ∀ n, d ≤ n → n ≤ b → (A.power n).Restr ((diagonal (c n)).times (B.power n))) :
    ∃ (D : ℕ) (m : ∀ n, Fin (c n) → ∀ i, (A.power n).site i → (B.power n).site i → 𝓞 K),
      0 < D ∧ ∀ n, d ≤ n → n ≤ b → ∀ x, (D : K) * (A.power n).val x =
        ∑ j, (B.power n).eval (fun i t => (m n j i (x i) t : K)) := by
  classical
  let I := Finset.Icc d b
  choose M hM using fun n : ↥I =>
    diagonal_table (h n (Finset.mem_Icc.mp n.property).1 (Finset.mem_Icc.mp n.property).2)
  let X := Σ n : ↥I, Σ _ : Fin (c n), Σ i : ι, (A.power n).site i × (B.power n).site i
  let v : X → K := fun ⟨n, j, i, x, t⟩ => M n j i x t
  obtain ⟨D, hD, hz⟩ := clear_table v
  choose z hz using hz
  let m (n : ℕ) (j : Fin (c n)) (i : ι) (x : (A.power n).site i) (t : (B.power n).site i) :=
    if hn : n ∈ I then z ⟨⟨n, hn⟩, j, i, x, t⟩ else 0
  refine ⟨D ^ Fintype.card ι, m, pow_pos hD _, fun n hl hu x => ?_⟩
  have hn : n ∈ I := Finset.mem_Icc.mpr ⟨hl, hu⟩
  have he (j i t) : (m n j i (x i) t : K) = D * M ⟨n, hn⟩ j i (x i) t := by
    simp only [m, dif_pos hn, hz, v]
  rw [Nat.cast_pow, hM ⟨n, hn⟩ x, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by simp only [he, eval_scale])

end
end ZilberPink.Spectrum.Raw

/-!
## Rounding the inverse block denominator

A single dyadic scalar works at every archimedean embedding
and every entry of a tensor power. Its precision grows linearly
in the exponent of the power.
-/

namespace ZilberPink.Spectrum.Raw
variable {ι : Type} {K : Type*} [Fintype ι] [Field K] [NumberField K]

theorem scalar_round (A : Raw ι K) {D : ℕ} (hd : 0 < D) (w : ℕ) :
    ∃ e : ℕ, ∀ {n m q : ℕ}, m ≤ n → q ≤ n → ∃ j : ℕ, j ≤ 2 ^ (e * n) ∧
      ∀ (σ : K →+* ℂ) (x : (A.power m).Index),
        ‖σ ((A.power m).val x - (j : K) / 2 ^ (e * n) * ((D : K) ^ q * (A.power m).val x))‖ ≤
          ((2 : ℝ) ^ (w * n))⁻¹ := by
  obtain ⟨L, hL⟩ := Finite.exists_le (fun z : (K →+* ℂ) × A.Index => ‖z.1 (A.val z.2)‖)
  let M := max 1 L
  have hm : 1 ≤ M := le_max_left ..
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt ((D : ℝ) * M * 2 ^ w) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨e, fun {n m q} hmn hq => ?_⟩
  let T : ℕ := 2 ^ (e * n)
  let j := T / D ^ q
  let r := T % D ^ q
  have ht : 0 < T := by unfold T; positivity
  have hr : (r : ℝ) ≤ (D : ℝ) ^ n := by
    exact_mod_cast (Nat.mod_lt T (pow_pos hd q)).le.trans (Nat.pow_le_pow_right hd hq)
  refine ⟨j, Nat.div_le_self .., fun σ x => ?_⟩
  let a := (A.power m).val x
  have ha : ‖σ a‖ ≤ M ^ n := by
    refine le_trans ?_ (pow_le_pow_right₀ hm hmn)
    let y (t : Fin m) : A.Index := fun i => x i t
    change ‖σ (∏ t, A.val (y t))‖ ≤ _
    rw [map_prod, norm_prod]
    have hh (t : Fin m) : ‖σ (A.val (y t))‖ ≤ M := (hL (σ, y t)).trans (le_max_right ..)
    simpa only [Finset.prod_const, Finset.card_fin] using
      Finset.prod_le_prod (s := Finset.univ) (fun t _ => norm_nonneg _) (fun t _ => hh t)
  have hv : (r : K) + (D : K) ^ q * j = T := by exact_mod_cast Nat.mod_add_div T (D ^ q)
  have hu : (T : K) ≠ 0 := Nat.cast_ne_zero.mpr ht.ne'
  have hh : a - (j : K) / 2 ^ (e * n) * ((D : K) ^ q * a) = (r : K) * a / T := by
    rw [show (2 : K) ^ (e * n) = T by simp [T], div_mul_eq_mul_div, eq_div_iff hu,
      sub_mul, div_mul_cancel₀ _ hu, ← hv]
    ring
  rw [hh, map_div₀, map_mul, map_natCast, map_natCast, norm_div, norm_mul,
    Complex.norm_natCast, Complex.norm_natCast, ← one_div, div_le_div_iff₀ (Nat.cast_pos.mpr ht) (by positivity), one_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul hr ha (norm_nonneg _) (by positivity)) (by positivity)).trans ?_
  simpa only [T, Nat.cast_pow, Nat.cast_ofNat, mul_pow, pow_mul] using
    pow_le_pow_left₀ (by positivity) he.le n

end ZilberPink.Spectrum.Raw

/-!
## Integral maps on bounded groups of copies

Use the inequalities at exact spectral points. Choose one table
before the length and seed partition are given. Local maps are
integral and the scalar is common to the entire expansion.
-/

namespace ZilberPink.Spectrum.Raw
open scoped NumberField
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- All local matrix entries used for lengths in a fixed finite interval
lie in a finite set of algebraic integers. -/
abbrev Table (A B : Raw ι K) (c : ℕ → ℕ) :=
  ∀ l, Fin (c l) → ∀ i, (A.power l).site i → (B.power l).site i → 𝓞 K

variable {A B : Raw ι K} {n q : ℕ} {c : ℕ → ℕ}

/-- Evaluate the sum of products, one local restriction per block.
A summand chooses one row of the table independently in each block. -/
def expansion (M : Table A B c) (g : Fin q → List (List (Fin n))) (x : (A.power n).Index) : K :=
  ∑ j : (∀ k, Fin (c (size g k))), ∏ k,
    (B.power (size g k)).eval (fun i y => (M _ (j k) i (fun t => x i (position g k t)) y : K))

private theorem expansion_eq (D : ℕ) (M : Table A B c) (g : Fin q → List (List (Fin n)))
    (hg : Partition (List.ofFn g).flatten)
    (h : ∀ k x, (D:K) * (A.power (size g k)).val x =
      ∑ j, (B.power (size g k)).eval (fun i y => (M (size g k) j i (x i) y : K)))
    (x : (A.power n).Index) :
    expansion M g x = (D : K)^q * (A.power n).val x := by
  let z (k : Fin q) : (A.power (size g k)).Index := fun i t => x i (position g k t)
  let f (k : Fin q) (j : Fin (c (size g k))) :=
    (B.power (size g k)).eval (fun i y => (M (size g k) j i (z k i) y : K))
  have hk (k) : ∑ j, f k j = (D:K) * (A.power (size g k)).val (z k) := (h k _).symm
  change (∑ j : (∀ k, Fin (c (size g k))), ∏ k, f k (j k)) = _
  rw [← Fintype.prod_sum]
  simp only [hk, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact congrArg ((D:K)^q * ·) (prod_positions g hg (fun t => A.val (fun i => x i t)))

private theorem count_blocks (g : Fin q → List (List (Fin n)))
    (hg : Partition (List.ofFn g).flatten) (hl : ∀ k, 1 ≤ size g k) : q ≤ n := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun k _ => hl k)
  simpa [total_size g hg] using hh

private theorem count_terms (g : Fin q → List (List (Fin n)))
    (hg : Partition (List.ofFn g).flatten) (u : ℝ) (hu : ∀ k, (c (size g k) : ℝ) ≤ u ^ size g k) :
    (Fintype.card (∀ k, Fin (c (size g k))) : ℝ) ≤ u ^ n := by
  rw [Fintype.card_pi, Nat.cast_prod]
  simp only [Fintype.card_fin]
  refine (Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) (fun k _ => hu k)).trans_eq ?_
  rw [Finset.prod_pow_eq_pow_sum, total_size g hg]

variable [NumberField K] [Nonempty ι]

private theorem maps_for_interval (hB : ∃ x, B.val x ≠ 0) (u : ℝ) (hu : 1 < u) (b : ℕ)
    (hf : ∀ f : Tensor ι K →+* ℝ, MonotoneMap (· ≤ ·) f → f (Tensor.ofRaw A) ≤ f (Tensor.ofRaw B)) :
    ∃ (d D : ℕ) (c : ℕ → ℕ) (M : Table A B c), 0 < d ∧ b ≤ d ∧ 0 < D ∧
      ∀ l, d ≤ l → l ≤ 3*d → (c l : ℝ) ≤ u^l ∧ ∀ x, (D:K) * (A.power l).val x =
        ∑ j, (B.power l).eval (fun i y => (M l j i (x i) y : K)) := by
  have h := Tensor.bounded (ι := ι) (K := K)
  have hn := h.one ((Tensor.nonzero_iff B).mpr hB)
  obtain ⟨k, hk⟩ := (h.asymptotic_iff hn).mpr hf u hu
  let d := max b k + 1
  have hc (l : ℕ) : ∃ C : ℕ, d ≤ l → (C:ℝ) ≤ u^l ∧
      (A.power l).Restr ((diagonal C).times (B.power l)) := by
    by_cases hl : d ≤ l
    · obtain ⟨C, _, hr, hs⟩ := hk l (by unfold d at hl; omega)
      refine ⟨C, fun _ => ⟨hr.le, Tensor.restricts.mp ?_⟩⟩
      rwa [Tensor.times, Tensor.diagonal, Tensor.power, Tensor.power]
    exact ⟨0, fun h' => (hl h').elim⟩
  choose c hc using hc
  obtain ⟨D, M, hD, hM⟩ := block_table A B d (3*d) c (fun l hl _ => (hc l hl).2)
  exact ⟨d, D, c, M, by unfold d; omega, by unfold d; omega, hD,
    fun l hl hu => ⟨(hc l hl).1, hM l hl hu⟩⟩

/-- Non-strict comparison at every exact spectral point gives blocked
maps with any prescribed rate, accuracy and seed-size bound. The high
error vanishes. The dyadic scalar has size at most one. The table
and the block-size and denominator bounds are uniform in the length
and partition. -/
theorem exact_blocks (hB : ∃ x, B.val x ≠ 0)
    (hf : ∀ f : Tensor ι K →+* ℝ, MonotoneMap (· ≤ ·) f → f (Tensor.ofRaw A) ≤ f (Tensor.ofRaw B))
    (u : ℝ) (hu : 1 < u) (w b : ℕ) :
    ∃ (d e : ℕ) (c : ℕ → ℕ) (M : Table A B c), 0 < d ∧ ∀ n ≥ d,
      ∀ s : List (List (Fin n)), Partition s → (∀ t ∈ s, t.length ≤ b) →
        ∃ (q : ℕ) (g : Fin q → List (List (Fin n))) (j : ℕ), (List.ofFn g).flatten = s ∧
          (∀ k, d ≤ size g k ∧ size g k ≤ 3*d) ∧
          (Fintype.card (∀ k, Fin (c (size g k))) : ℝ) ≤ u^n ∧ j ≤ 2^(e*n) ∧
          ∀ (σ : K →+* ℂ) (x : (A.power n).Index),
            ‖σ ((A.power n).val x - (j:K) / 2^(e*n) * expansion M g x)‖ ≤
              ((2:ℝ)^(w*n))⁻¹ := by
  obtain ⟨d, D, c, M, hd, hb, hD, hM⟩ := maps_for_interval hB u hu b hf
  obtain ⟨e, he⟩ := scalar_round A hD w
  refine ⟨d, e, c, M, hd, fun n hn s hs hl => ?_⟩
  have hn' : d ≤ s.flatten.length := by simpa [hs.length_eq] using hn
  obtain ⟨q, g, heq, hg⟩ := group_seeds hd s (fun t ht => (hl t ht).trans hb) hn'
  have hp : Partition (List.ofFn g).flatten := by rwa [heq]
  have hq := count_blocks g hp (fun k => hd.trans_le (hg k).1)
  obtain ⟨j, hj, hj'⟩ := he le_rfl hq
  have hm (k) := hM (size g k) (hg k).1 (hg k).2
  refine ⟨q, g, j, heq, hg, count_terms g hp u (fun k => (hm k).1), hj, fun σ x => ?_⟩
  rw [expansion_eq D M g hp (fun k => (hm k).2)]
  exact hj' σ x

end
end ZilberPink.Spectrum.Raw

/-!
## Exact spectral comparison implies blocked comparison

For these comparisons the same partition works for all terms.
The high error can be taken to vanish.
-/

namespace ZilberPink.Spectrum
open scoped NumberField
noncomputable section
variable {n q : ℕ} (g : Fin q → List (List (Fin n)))

private theorem group_bijective (h : Partition (List.ofFn g).flatten) :
    Function.Bijective (fun t : Σ j, Fin (size g j) => position g t.1 t.2) := by
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  refine ⟨fun i => ?_, by simpa [Fintype.card_sigma] using total_size g h⟩
  have hi : i ∈ (List.ofFn g).flatten.flatten := h.mem_iff.mpr (by simp)
  obtain ⟨a, ha, hi⟩ := List.mem_flatten.mp hi
  obtain ⟨b, hb, ha⟩ := List.mem_flatten.mp ha
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
  obtain ⟨k, hk⟩ := List.mem_iff_get.mp (List.mem_flatten.mpr ⟨a, ha, hi⟩)
  exact ⟨⟨j, k⟩, hk⟩

private def grouped (h : Partition (List.ofFn g).flatten) (hp : ∀ j, 0 < size g j) : Blocks n :=
  ⟨q, size g, Equiv.ofBijective _ (group_bijective g h), hp⟩

private theorem group_coarsens (h : Partition (List.ofFn g).flatten) (hp : ∀ j, 0 < size g j) :
    (grouped g h hp).coarsens (List.ofFn g).flatten := by
  intro a ha
  obtain ⟨b, hb, ha⟩ := List.mem_flatten.mp ha
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hb
  let T := grouped g h hp
  have hx (x) (hx : x ∈ a) : (T.pos.symm x).1 = j := by
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp (List.mem_flatten.mpr ⟨a, ha, hx⟩)
    have he : T.pos ⟨j, k⟩ = x := hk
    rw [← he, Equiv.symm_apply_apply]
  exact fun x hx' y hy => (hx x hx').trans (hx y hy).symm

theorem Blocks.intervals {d : ℕ} (hd : 0 < d) (hn : d ≤ n) (s : List (List (Fin n)))
    (hs : Partition s) (h : ∀ t ∈ s, t.length ≤ d) :
    ∃ P : Blocks n, P.coarsens s ∧ ∀ j, d ≤ P.length j ∧ P.length j ≤ 3*d := by
  have hn' : d ≤ s.flatten.length := by simpa [hs.length_eq] using hn
  obtain ⟨q, g, he, hg⟩ := group_seeds hd s h hn'
  subst s
  have hl (j) : 0 < size g j := hd.trans_le (hg j).1
  exact ⟨grouped g hs hl, group_coarsens g hs hl, hg⟩

theorem Blocks.bounded (b : ℕ) (s : List (List (Fin n))) (hs : Partition s)
    (h : ∀ t ∈ s, t.length ≤ b) :
    ∃ P : Blocks n, P.coarsens s ∧ ∀ j, P.length j ≤ 3*(b+1) := by
  by_cases hn : b+1 ≤ n
  · obtain ⟨P, hP, ht⟩ := Blocks.intervals (by omega) hn s hs (fun t ht => (h t ht).trans (by omega))
    exact ⟨P, hP, fun j => (ht j).2⟩
  by_cases hz : n = 0
  · subst n
    let P : Blocks 0 := ⟨0, fun _ => 0, Equiv.equivOfIsEmpty _ _, fun j => j.elim0⟩
    exact ⟨P, fun _ _ x => x.elim0, fun j => j.elim0⟩
  let E : (Σ _ : Fin 1, Fin n) ≃ Fin n :=
    ⟨fun t => t.2, fun j => ⟨0, j⟩, by rintro ⟨j, k⟩; rw [Fin.eq_zero j], fun _ => rfl⟩
  let P : Blocks n := ⟨1, fun _ => n, E, fun _ => Nat.pos_of_ne_zero hz⟩
  exact ⟨P, fun _ _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _, fun _ => show n ≤ _ by omega⟩

namespace Raw
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K] {A B : Raw ι K}

theorem response_assemble (P : Blocks n) (M : ∀ j, Maps A B (P.length j)) (x : (A.power n).Index) :
    response (assemble P M) x =
      ∏ j, response (M j) (fun i t => x i (P.pos ⟨j, t⟩)) := by
  simp only [response, assemble, map_prod]
  exact eval_blocks A B P.length P.pos (fun j i y z => (M j i y z : K)) x

omit [DecidableEq ι] in
theorem table_entries {c : ℕ → ℕ} (M : Table A B c) (d : ℕ) :
    ∃ F : Finset (𝓞 K), ∀ l ≤ d, ∀ a i x y, M l a i x y ∈ F := by
  classical
  let S := Σ l : Fin (d+1), Σ _ : Fin (c l), Σ i : ι, (A.power l).site i × (B.power l).site i
  let f : S → 𝓞 K := fun ⟨l, a, i, x, y⟩ => M l a i x y
  refine ⟨Finset.univ.image f, fun l hl a i x y => ?_⟩
  exact Finset.mem_image.mpr ⟨⟨⟨l, by omega⟩, a, i, x, y⟩, Finset.mem_univ _, rfl⟩

variable [NumberField K]

theorem dyadic_nat (e n j : ℕ) (hj : j ≤ 2^(e*n)) :
    DyadicBound e n ((j:K) / 2^(e*n)) := by
  have hn : (2:K)^(e*n) ≠ 0 := pow_ne_zero _ (by norm_num)
  refine ⟨⟨j, by simp [mul_div_cancel₀ _ hn]⟩, fun σ => ?_⟩
  rw [map_div₀, map_natCast, map_pow, map_ofNat, norm_div, norm_pow]
  have hh : (j:ℝ) ≤ 2^(e*n) := by exact_mod_cast hj
  norm_num
  exact ((div_le_one (by positivity)).mpr hh).trans (one_le_pow₀ (by norm_num))

theorem Blocked.of_spectral [Nonempty ι] (hB : ∃ x, B.val x ≠ 0)
    (hf : ∀ f : Tensor ι K →+* ℝ, MonotoneMap (· ≤ ·) f → f (Tensor.ofRaw A) ≤ f (Tensor.ofRaw B)) :
    Blocked A B := by
  intro u hu w b
  obtain ⟨d, e, c, M, hd, hM⟩ := exact_blocks hB hf u hu w b
  obtain ⟨F, hF⟩ := table_entries M (3*d)
  refine ⟨3*d, e, d, F, fun n hn s hs hb => ?_⟩
  obtain ⟨q, g, j, heq, hg, hc, hj, h⟩ := hM n hn s hs hb
  have hp : Partition (List.ofFn g).flatten := by rwa [heq]
  have hl (k) := hd.trans_le (hg k).1
  let P := grouped g hp hl
  let V := ∀ k, Fin (c (size g k))
  let L (v : V) (k : Fin P.q) : Maps A B (P.length k) := M _ (v k)
  let z := (j:K) / 2^(e*n)
  refine blocked_test (fun _ : V => z) (fun v => assemble P (L v)) hc
    (fun _ => dyadic_nat e n j hj) (fun v => ?_) (fun x => ?_)
  · exact ⟨P, heq ▸ group_coarsens g hp hl, fun k => (hg k).2, L v,
      fun k i a b => hF _ (hg k).2 _ i a b, rfl⟩
  refine ⟨0, fun σ => ?_⟩
  simp only [map_zero, mul_zero, sub_zero, ← Finset.mul_sum, response_assemble]
  exact h σ x

theorem Blocked.of_restr [Nonempty ι] (h : A.Restr B) : Blocked A B := by
  by_cases hb : ∃ x, B.val x ≠ 0
  · exact .of_spectral hb (fun f hf => hf _ _ (Tensor.restricts.mpr h))
  push Not at hb
  obtain ⟨m, hm⟩ := h
  exact .of_zero (fun x => by rw [hm]; simp [hb])

end Raw
end
end ZilberPink.Spectrum
