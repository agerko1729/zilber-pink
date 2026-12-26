import ZilberPink.Spectrum.Local.Cost
import ZilberPink.ThermalPivots
import ZilberPink.Spectrum.Local.Envelope
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Short decompositions of tensor powers

In the expansion of a tensor power, words with the same letter counts
give arrays related by a permutation of the tensor positions. Grouping
these words requires a cost inequality only within one relabeling class.

See the short decomposition argument in OpenAI,
*Adelic comparison for tensors and Hodge filtrations*, §A7.
-/

namespace ZilberPink.Spectrum.Local
open Thermal (Word Counts count)
noncomputable section
variable {ι : Type} {K : Type*} [Field K]

/-- Ordinary subadditivity is required for relabeled copies of one array. -/
structure OrbitCost (c : Raw ι K → ℝ) : Prop where
  one : c .one = 1
  nonneg : ∀ A, 0 ≤ c A
  times : ∀ A B, c (Raw.times A B) = c A * c B
  relabel : ∀ {A B : Raw ι K}, A.Relabel B → c A = c B
  sum : ∀ {α : Type} (A : Raw ι K) (s : Finset α) (u : α → A.Index → K),
    (∀ i ∈ s, ∀ j ∈ s, Raw.Relabel { A with val := u i } { A with val := u j }) →
    c { A with val := ∑ i ∈ s, u i } ≤ ∑ i ∈ s, c { A with val := u i }

/-- A decomposition into at most m terms, allowing zero entries. -/
def Decomposition (c : Raw ι K → ℝ) (A : Raw ι K) (m : ℕ) (H : ℝ) : Prop :=
  ∃ u : Fin m → A.Index → K, A.val = ∑ i, u i ∧ ∑ i, c { A with val := u i } ≤ H

variable {c : Raw ι K → ℝ} {m n : ℕ}

private theorem count_perm {v w : Word n m} (h : count v = count w) :
    ∃ e : Equiv.Perm (Fin n), ∀ i, w (e i) = v i := by
  have he (j : Fin m) : Fintype.card {i // v i = j} = Fintype.card {i // w i = j} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    exact congrArg Fin.val (congrFun h j)
  let e := fun j => Fintype.equivOfCardEq (he j)
  exact ⟨Equiv.ofFiberEquiv e, Equiv.ofFiberEquiv_map e⟩

variable (A : Raw ι K) (u : Fin m → A.Index → K)

private def wordArray (v : Word n m) : Raw ι K :=
  { A.power n with val := fun x => ∏ t, u (v t) (fun i => x i t) }

private theorem word_relabel {v w : Word n m} (h : count v = count w) :
    (wordArray A u v).Relabel (wordArray A u w) := by
  obtain ⟨e, he⟩ := count_perm h
  refine ⟨fun i => e.arrowCongr (Equiv.refl (A.site i)), fun x => ?_⟩
  change (∏ t, u (v t) (fun i => x i t)) = ∏ t, u (w t) (fun i => x i (e.symm t))
  rw [← Equiv.prod_comp e (fun t => u (w t) (fun i => x i (e.symm t)))]
  simp only [he, Equiv.symm_apply_apply]

private theorem word_cost (hc : OrbitCost c) (v : Word n m) :
    c (wordArray A u v) = ∏ t, c { A with val := u (v t) } := by
  induction n with
  | zero =>
    have h : (wordArray A u v).Relabel Raw.one :=
      ⟨fun i => Equiv.ofUnique (Fin 0 → A.site i) Unit, fun _ => by simp [wordArray, Raw.one]⟩
    rw [hc.relabel h, hc.one, Fin.prod_univ_zero]
  | succ n ih =>
    let B := { A with val := u (v 0) }
    let C := wordArray A u (fun i : Fin n => v i.succ)
    have h : (wordArray A u v).Relabel (B.times C) :=
      ⟨fun i => (Fin.consEquiv (fun _ : Fin (n+1) => A.site i)).symm, fun _ => Fin.prod_univ_succ _⟩
    rw [hc.relabel h, hc.times, Fin.prod_univ_succ]
    exact congrArg (c B * ·) (ih _)

private theorem word_expansion (hu : A.val = ∑ i, u i) :
    (A.power n).val = ∑ v : Word n m, (fun x : (A.power n).Index => (wordArray A u v).val x) := by
  funext x
  rw [Finset.sum_apply]
  change (∏ t, A.val (fun i => x i t)) = ∑ v : Word n m, ∏ t, u (v t) (fun i => x i t)
  rw [hu]
  simp only [Finset.sum_apply, Fintype.prod_sum]

private theorem sum_word_cost (hc : OrbitCost c) :
    (∑ v : Word n m, c (wordArray A u v)) = (∑ i, c { A with val := u i })^n := by
  simp only [word_cost A u hc]
  rw [← Fintype.prod_sum (fun (_ : Fin n) (i : Fin m) => c { A with val := u i }),
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem sector_decomposition (hc : OrbitCost c) (hu : A.val = ∑ i, u i) :
    Decomposition c (A.power n) ((n+1)^m) ((∑ i, c { A with val := u i })^n) := by
  let W (v : Word n m) : (A.power n).Index → K := (wordArray A u v).val
  let S (b : Counts n m) := Finset.univ.filter (fun v : Word n m => count v = b)
  let V (b : Counts n m) := ∑ v ∈ S b, W v
  have hs (b : Counts n m) :
      c { A.power n with val := V b } ≤ ∑ v ∈ S b, c (wordArray A u v) := by
    apply hc.sum
    intro v hv w hw
    exact word_relabel A u ((Finset.mem_filter.mp hv).2.trans (Finset.mem_filter.mp hw).2.symm)
  have hN : Fintype.card (Counts n m) = (n+1)^m := by
    simp only [Counts, Fintype.card_fun, Fintype.card_fin]
  rw [← hN]
  let e := (Fintype.equivFin (Counts n m)).symm
  refine ⟨fun i => V (e i), ?_, ?_⟩
  · rw [e.sum_comp V, word_expansion A u hu]
    exact (Finset.sum_fiberwise Finset.univ count W).symm
  rw [e.sum_comp (fun b => c { A.power n with val := V b }), ← sum_word_cost A u hc]
  exact (Finset.sum_le_sum (fun b _ => hs b)).trans_eq
    (Finset.sum_fiberwise Finset.univ count (fun v => c (wordArray A u v)))

variable {A} {H : ℝ}

theorem Decomposition.power (h : Decomposition c A m H) (hc : OrbitCost c) (n : ℕ) :
    Decomposition c (A.power n) ((n+1)^m) (H^n) := by
  obtain ⟨u, hu, hle⟩ := h
  obtain ⟨v, hv, h⟩ := sector_decomposition (n := n) A u hc hu
  exact ⟨v, hv, h.trans (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => hc.nonneg _)) hle n)⟩

theorem Decomposition.of_lt (h : r c A < H) : ∃ m, Decomposition c A m H := by
  obtain ⟨l, he, hv⟩ := exists_decomposition A h
  refine ⟨l.length, l.get, ?_, ?_⟩
  · rw [← List.sum_ofFn, List.ofFn_get]
    exact he.symm
  change ∑ i, ((fun u => c { A with val := u }) ∘ l.get) i ≤ H
  rw [← List.sum_ofFn, ← List.map_ofFn, List.ofFn_get]
  exact hv.le

theorem Decomposition.bound (h : Decomposition c A m H) (hc : OrbitCost c) : r c A ≤ H := by
  obtain ⟨u, hu, hb⟩ := h
  have ht := r_sum A hc.nonneg Finset.univ u
  rw [← hu] at ht
  exact ht.trans ((Finset.sum_le_sum (fun i _ => r_le _ hc.nonneg)).trans hb)

theorem Decomposition.relabel (h : Decomposition c A m H) (hc : OrbitCost c)
    {B : Raw ι K} (hB : A.Relabel B) : Decomposition c B m H := by
  obtain ⟨u, hu, hh⟩ := h
  obtain ⟨e, he⟩ := hB.symm
  let v (i : Fin m) (x : B.Index) := u i (fun j => e j (x j))
  refine ⟨v, funext fun x => ?_, ?_⟩
  · rw [he, hu, Finset.sum_apply, Finset.sum_apply]
  have hv (i : Fin m) : c { B with val := v i } = c { A with val := u i } :=
    hc.relabel ⟨e, fun _ => rfl⟩
  simpa only [hv] using hh

theorem Decomposition.times_right (h : Decomposition c A m H) (hc : OrbitCost c) (B : Raw ι K) :
    Decomposition c (A.times B) m (H * c B) := by
  obtain ⟨u, hu, hh⟩ := h
  let v (i : Fin m) : (A.times B).Index → K := ({ A with val := u i }.times B).val
  refine ⟨v, funext fun x => ?_, ?_⟩
  · change A.val (fun j => (x j).1) * B.val (fun j => (x j).2) = _
    rw [hu, Finset.sum_apply, Finset.sum_apply, Finset.sum_mul]
    rfl
  have hv (i : Fin m) : c { A.times B with val := v i } = c { A with val := u i } * c B :=
    hc.times { A with val := u i } B
  simp only [hv, ← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right hh (hc.nonneg B)

theorem OrbitCost.power (hc : OrbitCost c) (A : Raw ι K) (n : ℕ) :
    c (A.power n) = c A ^ n := by
  induction n with
  | zero => rw [hc.relabel (Raw.Relabel.power_zero A), hc.one, pow_zero]
  | succ n ih => rw [hc.relabel (Raw.Relabel.power_succ A n), hc.times, ih, pow_succ]

private theorem power_mul (A : Raw ι K) (s n : ℕ) :
    (A.power (s*n)).Relabel ((A.power s).power n) := by
  induction n with
  | zero =>
    exact (Raw.Relabel.power_zero A).trans (Raw.Relabel.power_zero (A.power s)).symm
  | succ n ih =>
    rw [Nat.mul_succ]
    exact (Raw.Relabel.power_add A (s*n) s).trans
      ((ih.times (Raw.Relabel.refl _)).trans (Raw.Relabel.power_succ (A.power s) n).symm)

/-- Repeat a decomposition of a fixed power, then adjoin a remainder.
The number of summands is independent of the length of the remainder. -/
theorem Decomposition.power_remainder {s : ℕ} (h : Decomposition c (A.power s) m H)
    (hc : OrbitCost c) (n t : ℕ) :
    Decomposition c (A.power (s*n+t)) ((n+1)^m) (H^n * c A ^ t) := by
  have h' := (h.power hc n).relabel hc (power_mul A s n).symm
  rw [← hc.power A t]
  exact (h'.times_right hc (A.power t)).relabel hc (Raw.Relabel.power_add A (s*n) t).symm

end
end ZilberPink.Spectrum.Local

/-!
## Growth rates from short decompositions

Any strict upper bound on the rate is eventually realized with
subexponentially many terms. Conversely, a decomposition of even
one positive power bounds the rate.
-/

namespace ZilberPink.Spectrum.Local
open Filter
noncomputable section

variable {ι : Type} {K : Type*} [Field K] {c : Raw ι K → ℝ}

theorem Decomposition.mono {A : Raw ι K} {m : ℕ} {H H' : ℝ}
    (h : Decomposition c A m H) (hk : H ≤ H') : Decomposition c A m H' := by
  obtain ⟨u, hu, hh⟩ := h
  exact ⟨u, hu, hh.trans hk⟩

private theorem polynomial_le {u : ℝ} (hu : 1 < u) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, ((n : ℝ)+1)^m ≤ u^n := by
  have hp := zero_lt_one.trans hu
  have ht := (tendsto_pow_const_div_const_pow_of_one_lt m hu).eventually
    (gt_mem_nhds (inv_pos.mpr hp))
  obtain ⟨N, hN⟩ := eventually_atTop.mp ht
  filter_upwards [eventually_ge_atTop N] with n hn
  have h := (div_lt_iff₀ (pow_pos hp (n+1))).mp (hN (n+1) (by omega))
  rw [Nat.cast_add, Nat.cast_one, pow_succ', ← mul_assoc, inv_mul_cancel₀ hp.ne', one_mul] at h
  exact h.le

private theorem remainder_le {a t v : ℝ} (ha : 0 ≤ a) (ht : 0 < t) (hv : t < v)
    {s : ℕ} (hs : 0 < s) :
    ∀ᶠ n : ℕ in atTop, (t^s)^(n/s) * a^(n%s) ≤ v^n := by
  let C := max 1 (a/t)
  have hC : 1 ≤ C := le_max_left _ _
  have hA : a ≤ C*t := (div_le_iff₀ ht).mp (le_max_right _ _)
  have hV := (one_lt_div ht).mpr hv
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (C^s) hV
  filter_upwards [eventually_ge_atTop N] with n hn
  have he : s*(n/s) + n%s = n := Nat.div_add_mod n s
  calc
    (t^s)^(n/s) * a^(n%s) ≤ (t^s)^(n/s) * (C*t)^(n%s) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hA _) (pow_nonneg (pow_nonneg ht.le _) _)
    _ = C^(n%s) * t^n := by rw [mul_pow, mul_left_comm, ← pow_mul, ← pow_add, he]
    _ ≤ (v/t)^n * t^n := mul_le_mul_of_nonneg_right
      ((pow_le_pow_right₀ hC (Nat.mod_lt n hs).le).trans (hN.le.trans (pow_le_pow_right₀ hV.le hn)))
      (pow_nonneg ht.le _)
    _ = v^n := by rw [← mul_pow, div_mul_cancel₀ _ ht.ne']

variable (hc : OrbitCost c) (hr : ValidCost (r c)) (A : Regular ι K)
include hc hr

/-- A polynomial length bound works for every sufficiently large power.
The degree can depend on the gap between v and the rate. -/
theorem polynomial_of_rate_lt {v : ℝ} (hv : rate (r c) A < v) :
    ∃ d : ℕ, ∀ᶠ n : ℕ in atTop, ∃ m ≤ (n+1)^d, Decomposition c (A.val.power n) m (v^n) := by
  obtain ⟨t, ht, htv⟩ := exists_between hv
  have ht' : 0 < t := (rate_pos (r c) A).trans ht
  have hex : ∃ s, r c (A.val.power s) < t^s := by
    by_contra! h
    exact ht.not_ge (le_rate hr A h)
  obtain ⟨s, hs⟩ := hex
  have hs' : 0 < s := by
    rcases s.eq_zero_or_pos with rfl | hs'
    · rw [hr.relabel (Raw.Relabel.power_zero _), hr.one, pow_zero] at hs
      exact (lt_irrefl _ hs).elim
    exact hs'
  obtain ⟨d, hd⟩ := Decomposition.of_lt hs
  refine ⟨d, ?_⟩
  filter_upwards [remainder_le (hc.nonneg A.val) ht' htv hs'] with n hn
  have he := hd.power_remainder hc (n/s) (n%s)
  rw [Nat.div_add_mod] at he
  exact ⟨_, Nat.pow_le_pow_left (Nat.succ_le_succ (Nat.div_le_self n s)) d, he.mono hn⟩

theorem short_of_rate_lt {u v : ℝ} (hu : 1 < u) (hv : rate (r c) A < v) :
    ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, (m : ℝ) ≤ u^n ∧ Decomposition c (A.val.power n) m (v^n) := by
  obtain ⟨d, hd⟩ := polynomial_of_rate_lt hc hr A hv
  filter_upwards [hd, polynomial_le hu d] with n hn ht
  obtain ⟨m, hm, h⟩ := hn
  have hm' : (m : ℝ) ≤ (n+1)^d := by exact_mod_cast hm
  exact ⟨m, hm'.trans ht, h⟩

/-- A single positive length suffices for the reverse implication.
No restriction on the number of summands is needed. -/
theorem rate_le_of_decomposition {v : ℝ} (hv : 0 ≤ v) {m n : ℕ} (hn : 0 < n)
    (h : Decomposition c (A.val.power n) m (v^n)) : rate (r c) A ≤ v := by
  by_contra! ht
  exact (pow_lt_pow_left₀ ht hv hn.ne').not_ge ((rate_pow_le hr A n).trans (h.bound hc))

/-- The decomposition may be given in a different format. We only
need an additive map taking the sum back to the power, with the
infimal target costs controlled term by term. -/
theorem rate_le_of_map_decomposition {v : ℝ} (hv : 0 ≤ v) {m n : ℕ} (hn : 0 < n)
    {τ : Type} {F : Type*} [Field F] {d : Raw τ F → ℝ} {B : Raw τ F}
    (h : Decomposition d B m (v^n)) (L : (B.Index → F) →+ ((A.val.power n).Index → K))
    (he : (A.val.power n).val = L B.val)
    (hL : ∀ u, r c { A.val.power n with val := L u } ≤ d { B with val := u }) :
    rate (r c) A ≤ v := by
  obtain ⟨u, hu, hh⟩ := h
  have he' : (A.val.power n).val = ∑ i, L (u i) := by rw [he, hu, map_sum]
  have hb := r_sum (A.val.power n) hc.nonneg Finset.univ (fun i => L (u i))
  rw [← he'] at hb
  have h' := hb.trans ((Finset.sum_le_sum (fun i _ => hL (u i))).trans hh)
  by_contra! ht
  exact (pow_lt_pow_left₀ ht hv hn.ne').not_ge ((rate_pow_le hr A n).trans h')

/-- Eventual short decompositions at every strictly larger base
characterize the growth rate. -/
theorem rate_le_iff_short {v : ℝ} (hv : 0 ≤ v) :
    rate (r c) A ≤ v ↔ ∀ u : ℝ, 1 < u → ∀ t : ℝ, v < t →
      ∀ᶠ n : ℕ in atTop, ∃ m : ℕ, (m : ℝ) ≤ u^n ∧ Decomposition c (A.val.power n) m (t^n) := by
  refine ⟨fun h _ hu _ ht => short_of_rate_lt hc hr A hu (h.trans_lt ht), fun h => ?_⟩
  refine le_of_forall_gt_imp_ge_of_dense fun t ht => ?_
  obtain ⟨n, hn, m, _, hm⟩ := ((eventually_gt_atTop (0 : ℕ)).and (h 2 one_lt_two t ht)).exists
  exact rate_le_of_decomposition hc hr A (hv.trans ht.le) hn hm

end
end ZilberPink.Spectrum.Local
