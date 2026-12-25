import ZilberPink.Spectrum.Blocked
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform archimedean bounds for blocked restrictions

Each local entry is a product of at most n factors from a fixed
finite set. Tensor powers, matrix products across the legs and
the outer sum therefore have exponential bounds in n.
-/

namespace ZilberPink.Spectrum
open scoped NumberField
noncomputable section

theorem Blocks.count_le {n : ℕ} (P : Blocks n) : P.q ≤ n := by
  let f := fun j => P.pos ⟨j, ⟨0, P.nonempty j⟩⟩
  have hi : Function.Injective f := fun _ _ h => congrArg Sigma.fst (P.pos.injective h)
  simpa using Fintype.card_le_of_injective f hi

namespace Raw
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

theorem card_power_index (B : Raw ι K) (n : ℕ) :
    Fintype.card (B.power n).Index = Fintype.card B.Index ^ n := by
  let e : (B.power n).Index ≃ (Fin n → B.Index) :=
    ⟨fun x j i => x i j, fun x i j => x j i, fun _ => rfl, fun _ => rfl⟩
  simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_congr e

private theorem exponential (u : ℝ) : ∃ E : ℕ, ∀ n : ℕ, u ^ n ≤ (2 : ℝ) ^ (E * n) := by
  obtain ⟨E, hE⟩ := pow_unbounded_of_one_lt |u| (show (1 : ℝ) < 2 by norm_num)
  refine ⟨E, fun n => (le_abs_self _).trans ?_⟩
  rw [abs_pow, pow_mul]
  exact pow_le_pow_left₀ (abs_nonneg _) hE.le n

theorem card_bound (B : Raw ι K) : ∃ E : ℕ, ∀ n : ℕ, (Fintype.card (B.power n).Index : ℝ) ≤ 2 ^ (E * n) := by
  obtain ⟨E, h⟩ := exponential (Fintype.card B.Index)
  exact ⟨E, fun n => by rw [card_power_index, Nat.cast_pow]; exact h n⟩

private theorem uniform {X : Type*} [Finite X] (f : X → ℝ) : ∃ E : ℕ, ∀ x, f x ≤ 2 ^ E := by
  obtain ⟨L, hL⟩ := Finite.exists_le f
  obtain ⟨E, hE⟩ := pow_unbounded_of_one_lt L (show (1 : ℝ) < 2 by norm_num)
  exact ⟨E, fun x => (hL x).trans hE.le⟩

variable [NumberField K]

theorem map_bound (F : Finset (𝓞 K)) :
    ∃ E : ℕ, ∀ {I : Type} {A B : Raw I K} {n s d} {L : Maps A B n}, Factors s d F L →
      ∀ (σ : K →+* ℂ) i x y, ‖σ (L i x y : K)‖ ≤ 2 ^ (E * n) := by
  obtain ⟨E, hE⟩ := uniform (fun z : (K →+* ℂ) × ↥F => ‖z.1 (z.2.val : K)‖)
  refine ⟨E, ?_⟩
  rintro I A B n s d L ⟨P, _, _, M, hM, rfl⟩ σ i x y
  let t := fun j => M j i (fun k => x (P.pos ⟨j, k⟩)) (fun k => y (P.pos ⟨j, k⟩))
  let f := σ.comp (algebraMap (𝓞 K) K)
  change ‖f (∏ j, t j)‖ ≤ _
  rw [map_prod, norm_prod, pow_mul]
  have hh (j) : ‖f (t j)‖ ≤ 2 ^ E := hE (σ, ⟨t j, hM ..⟩)
  calc
    _ ≤ ∏ _ : Fin P.q, (2 : ℝ) ^ E := Finset.prod_le_prod (fun _ _ => norm_nonneg _) (fun j _ => hh j)
    _ ≤ _ := by
      rw [Finset.prod_const, Finset.card_fin]
      exact pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) P.count_le

omit [DecidableEq ι] in
theorem power_entry_bound (B : Raw ι K) :
    ∃ E : ℕ, ∀ n (σ : K →+* ℂ) (x : (B.power n).Index), ‖σ ((B.power n).val x)‖ ≤ 2 ^ (E * n) := by
  obtain ⟨E, hE⟩ := uniform (fun z : (K →+* ℂ) × B.Index => ‖z.1 (B.val z.2)‖)
  refine ⟨E, fun n σ x => ?_⟩
  let y (j : Fin n) : B.Index := fun i => x i j
  change ‖σ (∏ j, B.val (y j))‖ ≤ _
  rw [map_prod, norm_prod, pow_mul]
  have hh (j : Fin n) : ‖σ (B.val (y j))‖ ≤ 2 ^ E := hE (σ, y j)
  simpa only [Finset.prod_const, Finset.card_fin] using
    Finset.prod_le_prod (s := Finset.univ) (fun j _ => norm_nonneg _) (fun j _ => hh j)

omit [DecidableEq ι] in
theorem coefficient_bound (A B : Raw ι K) (F : Finset (𝓞 K)) :
    ∃ E : ℕ, ∀ {n s d} {L : Maps A B n}, Factors s d F L →
      ∀ (σ : K →+* ℂ) (x : (A.power n).Index) (y : (B.power n).Index),
        ‖σ (∏ i, (L i (x i) (y i) : K))‖ ≤ 2 ^ (E * n) := by
  obtain ⟨E, hE⟩ := map_bound F
  refine ⟨E * Fintype.card ι, fun {n s d L} h σ x y => ?_⟩
  rw [map_prod, norm_prod, mul_right_comm, pow_mul]
  simpa only [Finset.prod_const, Finset.card_univ] using
    Finset.prod_le_prod (s := Finset.univ) (fun i _ => norm_nonneg _) (fun i _ => hE h σ i (x i) (y i))

private theorem sum_bound {X : Type*} [Fintype X] {n e E : ℕ} (f : X → ℂ)
    (hc : (Fintype.card X : ℝ) ≤ 2 ^ (e * n)) (hf : ∀ x, ‖f x‖ ≤ 2 ^ (E * n)) :
    ‖∑ x, f x‖ ≤ 2 ^ ((e + E) * n) := by
  calc
    _ ≤ ∑ _ : X, (2 : ℝ) ^ (E * n) := (norm_sum_le _ _).trans (Finset.sum_le_sum (fun x _ => hf x))
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_mul, pow_add]
      exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem response_bound (A B : Raw ι K) (F : Finset (𝓞 K)) :
    ∃ E : ℕ, ∀ {n s d} {L : Maps A B n}, Factors s d F L →
      ∀ (σ : K →+* ℂ) x, ‖σ (response L x)‖ ≤ 2 ^ (E * n) := by
  obtain ⟨e, he⟩ := card_bound B
  obtain ⟨f, hf⟩ := coefficient_bound A B F
  obtain ⟨g, hg⟩ := power_entry_bound B
  refine ⟨e + (f + g), fun {n s d L} hL σ x => ?_⟩
  rw [response, eval, map_sum]
  refine sum_bound _ (he n) (fun y => ?_)
  rw [map_mul, norm_mul, add_mul, pow_add]
  exact mul_le_mul (hf hL σ x y) (hg n σ y) (norm_nonneg _) (by positivity)

theorem output_bound (A B : Raw ι K) (u : ℝ) (e : ℕ) (F : Finset (𝓞 K)) :
    ∃ H : ℕ, ∀ {n r : ℕ} {s : List (List (Fin n))} {d : ℕ} (a : Fin r → K) (L : Fin r → Maps A B n),
      (r : ℝ) ≤ u ^ n → (∀ j, DyadicBound e n (a j)) → (∀ j, Factors s d F (L j)) →
        ∀ (σ : K →+* ℂ) x, ‖σ (output a L x)‖ ≤ 2 ^ (H * n) := by
  obtain ⟨f, hf⟩ := response_bound A B F
  obtain ⟨g, hg⟩ := exponential u
  refine ⟨g + (e + f), fun {n r s d} a L hr ha hL σ x => ?_⟩
  rw [output, map_sum]
  refine sum_bound _ (by simpa using hr.trans (hg n)) (fun j => ?_)
  rw [map_mul, norm_mul, add_mul, pow_add]
  exact mul_le_mul ((ha j).2 σ) (hf (hL j) σ x) (norm_nonneg _) (by positivity)

end Raw
end
end ZilberPink.Spectrum

/-!
## Precision loss in a blocked substitution

A surplus of l in the requested precision absorbs up to 2^(l n)
terms. A further surplus of e absorbs denominators and growth
of size 2^(e n), simultaneously.
-/

namespace ZilberPink.Spectrum.Raw
open scoped NumberField
noncomputable section
variable {K : Type*} [Field K] {w e l n : ℕ} {x y : K}

theorem DyadicBound.mul (hx : DyadicBound e n x) (hy : DyadicBound l n y) :
    DyadicBound (e+l) n (x*y) := by
  obtain ⟨a, ha⟩ := hx.1
  obtain ⟨b, hb⟩ := hy.1
  refine ⟨⟨a*b, ?_⟩, fun σ => ?_⟩
  · rw [add_mul, pow_add, mul_mul_mul_comm, ha, hb]; rfl
  rw [map_mul, norm_mul, add_mul, pow_add]
  exact mul_le_mul (hx.2 σ) (hy.2 σ) (norm_nonneg _) (by positivity)

theorem Accurate.mul (hx : DyadicBound e n x) (hy : Accurate (w+e) n y) :
    Accurate w n (x*y) := by
  obtain ⟨a, ha⟩ := hx.1
  obtain ⟨b, hb⟩ := hy
  refine ⟨a*b, fun σ => ?_⟩
  have he : x*y - 2^(w*n) * ((a*b : 𝓞 K) : K) =
      x * (y - 2^((w+e)*n) * (b:K)) := by
    change x*y - 2^(w*n) * ((a:K) * b) = _
    rw [← ha, add_mul, pow_add]
    ring
  rw [he, map_mul, norm_mul]
  refine (mul_le_mul (hx.2 σ) (hb σ) (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [add_mul, pow_add]
  field_simp

theorem Accurate.sum {α : Type*} [Fintype α] {a : α → K}
    (hc : (Fintype.card α : ℝ) ≤ 2^(l*n)) (h : ∀ i, Accurate (w+l) n (a i)) :
    Accurate w n (∑ i, a i) := by
  choose z hz using h
  refine ⟨2^(l*n) * ∑ i, z i, fun σ => ?_⟩
  change ‖σ (_ - _ * (algebraMap (𝓞 K) K) (2^(l*n) * ∑ i, z i))‖ ≤ _
  rw [map_mul, map_pow, map_ofNat, map_sum, ← mul_assoc, ← pow_add, ← add_mul,
    Finset.mul_sum, ← Finset.sum_sub_distrib, map_sum]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun i _ => hz i σ)).trans ?_)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
  rw [add_mul, pow_add]
  field_simp

theorem Accurate.add (hn : 0 < n) (hx : Accurate (w+1) n x) (hy : Accurate (w+1) n y) :
    Accurate w n (x+y) := by
  have hb : (Fintype.card Bool : ℝ) ≤ 2^(1*n) := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ n from hn)
  have h (j : Bool) : Accurate (w+1) n (if j then x else y) := by
    cases j
    · exact hy
    · exact hx
  simpa [add_comm] using Accurate.sum hb h

theorem DyadicBound.weaken {e' n' : ℕ} (h : DyadicBound e n x) (hl : e*n ≤ e'*n') :
    DyadicBound e' n' x := by
  obtain ⟨a, ha⟩ := h.1
  refine ⟨?_, fun σ => (h.2 σ).trans (pow_le_pow_right₀ (by norm_num) hl)⟩
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hl
  refine ⟨a*2^k, ?_⟩
  change _ = (algebraMap (𝓞 K) K) _
  rw [map_mul, map_pow, map_ofNat, hk, pow_add, mul_right_comm, ha]

theorem Accurate.weaken {w' n' : ℕ} (h : Accurate w n x) (hl : w'*n' ≤ w*n) :
    Accurate w' n' x := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hl
  refine ⟨2^k*a, fun σ => ?_⟩
  change ‖σ (_ - _ * (algebraMap (𝓞 K) K) _)‖ ≤ _
  rw [map_mul, map_pow, map_ofNat, ← mul_assoc, ← pow_add, ← hk]
  exact (ha σ).trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hl))

theorem Accurate.zero (w n : ℕ) : Accurate w n (0:K) := ⟨0, by simp⟩

end
end ZilberPink.Spectrum.Raw

/-!
## Substitution into a local restriction

The inner comparison may vary with the outer summand. An estimate
on its loss needs only the data of the outer test.
-/

namespace ZilberPink.Spectrum.Raw
open scoped NumberField
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  {A B C : Raw ι K} {n r : ℕ}

def composeMaps (L : Maps A B n) (M : Maps B C n) : Maps A C n :=
  fun i x y => ∑ z, L i x z * M i z y

def weight (L : Maps A B n) (x : (A.power n).Index) (y : (B.power n).Index) : K :=
  ∏ i, (L i (x i) (y i) : K)

theorem response_comp (L : Maps A B n) (M : Maps B C n) (x : (A.power n).Index) :
    response (composeMaps L M) x = ∑ y, weight L x y * response M y := by
  let e := algebraMap (𝓞 K) K
  unfold response eval composeMaps weight
  change (∑ z : (C.power n).Index, (∏ i, e (∑ y, L i (x i) y * M i y (z i))) *
    (C.power n).val z) = _
  simp only [map_sum, map_mul, Fintype.prod_sum, Finset.sum_mul, Finset.mul_sum,
    Finset.prod_mul_distrib, mul_assoc]
  rw [Finset.sum_comm]

private theorem difference (L : Maps A B n) (b : Fin r → K) (M : Fin r → Maps B C n)
    (x : (A.power n).Index) :
    response L x - ∑ i, b i * response (composeMaps L (M i)) x =
      ∑ y, weight L x y * ((B.power n).val y - output b M y) := by
  simp only [response_comp, mul_sub, Finset.sum_sub_distrib, output, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun j _ => ?_))
  rw [mul_left_comm]

omit [DecidableEq ι] in
theorem weight_bound [NumberField K] (F : Finset (𝓞 K)) (A B : Raw ι K) :
    ∃ D, ∀ {n d s} (L : Maps A B n), Factors s d F L → ∀ x y, DyadicBound D n (weight L x y) := by
  obtain ⟨D, hD⟩ := coefficient_bound A B F
  refine ⟨D, fun {n d s} L h x y => ⟨⟨2^(D*n) * ∏ i, L i (x i) (y i), ?_⟩, fun σ => hD h σ x y⟩⟩
  change _ = (algebraMap (𝓞 K) K) _
  rw [map_mul, map_pow, map_ofNat, map_prod]
  rfl

/-- The loss bound is chosen before all inner parameters. -/
theorem substitution [NumberField K] (A B : Raw ι K) (u : ℝ) (e : ℕ) (F : Finset (𝓞 K)) :
    ∃ D : ℕ, ∀ {n r w d s} {C : Raw ι K} (a : Fin r → K) (L : Fin r → Maps A B n)
      (k : Fin r → ℕ) (b : ∀ i, Fin (k i) → K) (M : ∀ i, Fin (k i) → Maps B C n),
      (r : ℝ) ≤ u^n → (∀ i, DyadicBound e n (a i)) → (∀ i, Factors s d F (L i)) →
      (∀ i x, Accurate (w+D) n ((B.power n).val x - output (b i) (M i) x)) →
      ∀ x, Accurate w n (output a L x -
        ∑ t : Σ i, Fin (k i), a t.1 * b t.1 t.2 * response (composeMaps (L t.1) (M t.1 t.2)) x) := by
  obtain ⟨l, hl⟩ := card_bound B
  obtain ⟨g, hg⟩ := weight_bound F A B
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt |u| (show 1 < (2:ℝ) by norm_num)
  refine ⟨t+e+l+g, fun {n r w d s C} a L k b M hr ha hL hM x => ?_⟩
  have hc : (Fintype.card (Fin r) : ℝ) ≤ 2^(t*n) := by
    rw [Fintype.card_fin, pow_mul]
    refine (hr.trans (le_abs_self _)).trans ?_
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) ht.le _
  rw [Fintype.sum_sigma, output, ← Finset.sum_sub_distrib]
  apply Accurate.sum hc
  intro j
  simp only [mul_assoc, ← Finset.mul_sum, ← mul_sub]
  apply Accurate.mul (ha j)
  rw [difference]
  apply Accurate.sum (hl n)
  intro y
  apply Accurate.mul (hg _ (hL j) _ _)
  simpa [add_assoc] using hM j y

end
end ZilberPink.Spectrum.Raw
