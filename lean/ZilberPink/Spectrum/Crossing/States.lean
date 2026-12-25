import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.Ring
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Fermion states with bounded doubled energy -/

namespace ZilberPink.Spectrum.Fermion

def energy (I : Finset ℕ) := ∑ i ∈ I, (2 * i + 1)

def states (n : ℕ) := (Finset.range n).powerset.filter (fun I => energy I ≤ n)

def count (n : ℕ) := (states n).card

@[simp] theorem mem_states {I : Finset ℕ} {n : ℕ} : I ∈ states n ↔ energy I ≤ n := by
  simp only [states, Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  intro h i hi
  have hl : 2 * i + 1 ≤ energy I := Finset.single_le_sum (f := fun j => 2*j+1) (fun _ _ => Nat.zero_le _) hi
  exact Finset.mem_range.mpr (by omega)

theorem count_mono : Monotone count := fun _ _ h =>
  Finset.card_le_card (fun _ hi => mem_states.mpr ((mem_states.mp hi).trans h))

theorem count_pos (n : ℕ) : 0 < count n :=
  Finset.card_pos.mpr ⟨∅, mem_states.mpr (by simp [energy])⟩

theorem count_one : count 1 = 2 := by decide

end ZilberPink.Spectrum.Fermion

/-!
## Interleaving bounded-energy states

Assign each input a residue class modulo k. Reversing the order
of the classes gives a second encoding. Their average energy
equals k times the total input energy.
-/

namespace ZilberPink.Spectrum.Fermion
variable {k : ℕ}

private def residue (e : Equiv.Perm (Fin k)) : (Σ _ : Fin k, ℕ) ↪ ℕ where
  toFun z := z.2 * k + (e z.1).val
  inj' := by
    rintro ⟨j, i⟩ ⟨l, t⟩ h
    letI : NeZero k := ⟨by have := j.isLt; omega⟩
    have he : (i, e j) = (t, e l) := (Nat.divModEquiv k).symm.injective h
    obtain ⟨hi, hj⟩ := Prod.mk.inj he
    rw [hi, e.injective hj]

private def mix (e : Equiv.Perm (Fin k)) (I : Fin k → Finset ℕ) : Finset ℕ :=
  (Finset.univ.sigma I).map (residue e)

private theorem mix_injective (e : Equiv.Perm (Fin k)) : Function.Injective (mix e) := by
  intro I J he
  have h := Finset.map_injective (residue e) he
  ext j i
  simpa using Finset.ext_iff.mp h ⟨j, i⟩

private theorem mix_energy (I : Fin k → Finset ℕ) :
    energy (mix (Equiv.refl _) I) + energy (mix Fin.revPerm I) = 2 * k * ∑ j, energy (I j) := by
  simp only [energy, mix, Finset.sum_map, Finset.sum_sigma, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have h : j.val + j.rev.val + 1 = k := by
    change j.val + (k - (j.val + 1)) + 1 = k
    have := j.isLt
    omega
  change 2 * (i*k+j.val) + 1 + (2 * (i*k+j.rev.val) + 1) = _
  calc
    _ = 4*i*k + 2*(j.val + j.rev.val + 1) := by ring
    _ = _ := by rw [h]; ring

theorem interleave (n k : ℕ) : count n ^ k ≤ 2 * count (k^2 * n) := by
  classical
  let e (b : Bool) : Equiv.Perm (Fin k) := if b then Fin.revPerm else Equiv.refl _
  let V (I : Fin k → ↥(states n)) j := (I j).val
  have ok (I : Fin k → ↥(states n)) : ∃ b, mix (e b) (V I) ∈ states (k^2 * n) := by
    have hs : ∑ j, energy (V I j) ≤ k*n := by
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => mem_states.mp (I j).property)
    have hb : energy (mix (e false) (V I)) + energy (mix (e true) (V I)) ≤ 2*(k^2*n) :=
      (mix_energy _).le.trans ((Nat.mul_le_mul_left _ hs).trans_eq (by ring))
    by_cases h : energy (mix (e false) (V I)) ≤ k^2*n
    · exact ⟨false, mem_states.mpr h⟩
    exact ⟨true, mem_states.mpr (by omega)⟩
  choose b hb using ok
  let f (I : Fin k → ↥(states n)) : Bool × ↥(states (k^2*n)) :=
    (b I, ⟨mix (e (b I)) (V I), hb I⟩)
  have hf : Function.Injective f := by
    intro I J h
    have he : b I = b J := congrArg Prod.fst h
    have h' : mix (e (b I)) (V I) = mix (e (b J)) (V J) := congrArg (fun x => x.2.val) h
    rw [he] at h'
    exact funext fun j => Subtype.ext (congrFun (mix_injective _ h') j)
  simpa [count] using Fintype.card_le_of_injective f hf

end ZilberPink.Spectrum.Fermion

/-! ## Counting fermion states by exponential weights -/

namespace ZilberPink.Spectrum.Fermion

private theorem weight_sum (t : ℝ) (ht : 0 < t) (n : ℕ) :
    (∑ i ∈ Finset.range n, Real.exp (-t * (2 * (i : ℝ) + 1))) ≤ 1 / t := by
  have H (m : ℕ) :
      t * (∑ i ∈ Finset.range m, Real.exp (-t * (2 * (i : ℝ) + 1))) ≤
        1 - Real.exp (-t * m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      have h₁ : t * Real.exp (-t * (2 * (m : ℝ) + 1)) ≤
          t * Real.exp (-t * ((m : ℝ) + 1)) := by
        apply mul_le_mul_of_nonneg_left _ ht.le
        exact Real.exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left (by linarith [Nat.cast_nonneg (α := ℝ) m]) (neg_nonpos.mpr ht.le))
      have h₂ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp t)
        (Real.exp_pos (-t * ((m : ℝ) + 1))).le
      rw [← Real.exp_add, show t + -t * ((m : ℝ) + 1) = -t * m by ring] at h₂
      rw [Finset.sum_range_succ, Nat.cast_succ, mul_add]
      linarith
  rw [le_div_iff₀ ht, mul_comm]
  exact (H n).trans (sub_le_self _ (Real.exp_pos _).le)

private theorem weight_bound (t : ℝ) (ht : 0 < t) (n : ℕ) :
    Real.log (count n : ℝ) ≤ t * n + 1 / t := by
  have Hw (I : Finset ℕ) : Real.exp (-t * (energy I : ℝ)) =
      ∏ i ∈ I, Real.exp (-t * (2 * (i : ℝ) + 1)) := by
    simp only [energy, Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      Finset.mul_sum, Real.exp_sum]
  have H : (count n : ℝ) * Real.exp (-t * n) ≤ Real.exp (1 / t) := calc
    _ = ∑ _I ∈ states n, Real.exp (-t * n) := by simp [count]
    _ ≤ ∑ I ∈ states n, Real.exp (-t * (energy I : ℝ)) := by
      refine Finset.sum_le_sum fun I hI => Real.exp_le_exp.mpr ?_
      exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (mem_states.mp hI)) (neg_nonpos.mpr ht.le)
    _ ≤ ∑ I ∈ (Finset.range n).powerset, Real.exp (-t * (energy I : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => (Real.exp_pos _).le)
    _ = ∏ i ∈ Finset.range n, (Real.exp (-t * (2 * (i : ℝ) + 1)) + 1) := by
      simp_rw [Hw]
      rw [Finset.prod_add_one]
    _ ≤ Real.exp (∑ i ∈ Finset.range n, Real.exp (-t * (2 * (i : ℝ) + 1))) := by
      rw [Real.exp_sum]
      exact Finset.prod_le_prod (fun _ _ => by positivity) (fun _ _ => Real.add_one_le_exp _)
    _ ≤ Real.exp (1 / t) := Real.exp_le_exp.mpr (weight_sum t ht n)
  have hc : 0 < (count n : ℝ) := Nat.cast_pos.mpr (count_pos n)
  have hlog := Real.log_le_log (mul_pos hc (Real.exp_pos _)) H
  rw [Real.log_mul hc.ne' (Real.exp_ne_zero _), Real.log_exp, Real.log_exp] at hlog
  linarith

theorem count_bound (n : ℕ) : Real.log (count n : ℝ) ≤ 4 * Real.sqrt n := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp [show count 0 = 1 by decide]
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have hh := weight_bound (1 / Real.sqrt n) (one_div_pos.mpr hs) n
  have he : 1 / Real.sqrt n * n = Real.sqrt n := by
    rw [one_div, inv_mul_eq_iff_eq_mul₀ hs.ne']
    exact (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
  rw [he, one_div_one_div] at hh
  linarith

end ZilberPink.Spectrum.Fermion

/-!
## Growth under quadratic rescaling

The normalized logarithm converges to its supremum over positive
indices. Rounding the ratio of square roots costs a bounded error
in the logarithm for each fixed starting index.
-/

namespace ZilberPink.Spectrum.Fermion
open Filter

private theorem scale_lower (D : ℕ → ℕ) (hm : Monotone D) (hp : ∀ n, 0 < D n)
    (hs : ∀ n k : ℕ, D n ^ k ≤ 2 * D (k^2*n)) {n : ℕ} (hn : 0 < n) (m : ℕ) :
    Real.sqrt m * (Real.log (D n : ℝ) / Real.sqrt n) ≤
      Real.log (D m : ℝ) + (Real.log 2 + Real.log (D n : ℝ)) := by
  have hn' : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  let k := ⌊Real.sqrt m / Real.sqrt n⌋₊
  have hlo : (k : ℝ) * Real.sqrt n ≤ Real.sqrt m :=
    (le_div_iff₀ hn').mp (Nat.floor_le (div_nonneg (Real.sqrt_nonneg _) hn'.le))
  have hk : k^2*n ≤ m := by
    have h := pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg k) hn'.le) hlo 2
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), Real.sq_sqrt (Nat.cast_nonneg m)] at h
    exact_mod_cast h
  have hD : (D n : ℝ) ^ k ≤ 2 * D m := by
    exact_mod_cast (hs n k).trans (Nat.mul_le_mul_left 2 (hm hk))
  have he := Real.log_le_log (pow_pos (Nat.cast_pos.mpr (hp n)) k) hD
  rw [Real.log_pow, Real.log_mul two_ne_zero (Nat.cast_ne_zero.mpr (hp m).ne')] at he
  have hu : Real.sqrt m / Real.sqrt n ≤ (k : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  calc
    _ = (Real.sqrt m / Real.sqrt n) * Real.log (D n : ℝ) := by ring
    _ ≤ (k + 1) * Real.log (D n : ℝ) :=
      mul_le_mul_of_nonneg_right hu (Real.log_nonneg (Nat.one_le_cast.mpr (hp n)))
    _ ≤ _ := by linarith only [he]

theorem mode_limit (D : ℕ → ℕ) (hm : Monotone D) (hp : ∀ n, 0 < D n) (h₁ : D 1 = 2)
    (hu : ∀ n : ℕ, Real.log (D n : ℝ) ≤ 4 * Real.sqrt n)
    (hs : ∀ n k : ℕ, D n ^ k ≤ 2 * D (k^2*n)) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => Real.log (D n : ℝ) / Real.sqrt n) atTop (nhds c) := by
  let f := fun n : ℕ => Real.log (D n : ℝ) / Real.sqrt n
  let S := f '' Set.Ioi 0
  have hmem : f 1 ∈ S := ⟨1, Nat.zero_lt_one, rfl⟩
  have hb : BddAbove S := by
    refine ⟨4, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    exact (div_le_iff₀ (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))).mpr (hu n)
  have hf : 0 < f 1 := by simpa [f, h₁] using Real.log_pos one_lt_two
  refine ⟨sSup S, hf.trans_le (le_csSup hb hmem), tendsto_order.mpr ⟨?_, ?_⟩⟩
  · intro a ha
    obtain ⟨_, ⟨n, hn, rfl⟩, han⟩ := exists_lt_of_lt_csSup ⟨_, hmem⟩ ha
    let B := Real.log 2 + Real.log (D n : ℝ)
    obtain ⟨N, hN⟩ := exists_nat_gt ((B / (f n - a)) ^ 2)
    filter_upwards [eventually_ge_atTop N] with m hm'
    have hl : (B / (f n - a)) ^ 2 < (m : ℝ) := hN.trans_le (Nat.cast_le.mpr hm')
    have hd : 0 < Real.sqrt m := Real.sqrt_pos.mpr ((sq_nonneg _).trans_lt hl)
    have he := (div_lt_iff₀ (sub_pos.mpr han)).mp (Real.lt_sqrt_of_sq_lt hl)
    have h := scale_lower D hm hp hs hn m
    change Real.sqrt m * f n ≤ Real.log (D m : ℝ) + B at h
    apply (lt_div_iff₀ hd).mpr
    linarith only [h, he]
  intro a ha
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact (le_csSup hb ⟨n, hn, rfl⟩).trans_lt ha

end ZilberPink.Spectrum.Fermion

/-!
## State counts at quadratic energy thresholds

The same positive constant governs every positive quadratic
scale. Deleting the empty state changes the logarithm by at
most log 2 once the first mode is available.
-/

namespace ZilberPink.Spectrum.Fermion
open Filter

theorem count_limit :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n : ℕ => Real.log (count n : ℝ) / Real.sqrt n) atTop (nhds c) :=
  mode_limit count count_mono count_pos count_one count_bound interleave

private theorem quadratic_atTop {N : ℕ → ℕ} {r : ℝ} (hr : 0 < r)
    (h : Tendsto (fun n : ℕ => (N n : ℝ) / (n:ℝ)^2) atTop (nhds r)) : Tendsto N atTop atTop := by
  refine tendsto_atTop.mpr fun m => ?_
  obtain ⟨k, hk⟩ := exists_nat_gt ((m:ℝ)/(r/2))
  filter_upwards [eventually_gt_atTop k, (tendsto_order.mp h).1 (r/2) (half_lt_self hr)] with n hn hlarge
  have hp : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr (by omega)
  have hs : (n:ℝ) ≤ (n:ℝ)^2 := by rw [pow_two]; exact le_mul_of_one_le_right (Nat.cast_nonneg n) hp
  have hu := (div_lt_iff₀ (half_pos hr)).mp ((hk.trans (Nat.cast_lt.mpr hn)).trans_le hs)
  have hl := (lt_div_iff₀ (pow_pos (zero_lt_one.trans_le hp) 2)).mp hlarge
  rw [mul_comm] at hu
  exact Nat.cast_le.mp (hu.trans hl).le

private theorem delete_one {a : ℕ} (ha : 2 ≤ a) :
    Real.log (a:ℝ) - Real.log 2 ≤ Real.log ((a-1:ℕ):ℝ) ∧
      Real.log ((a-1:ℕ):ℝ) ≤ Real.log (a:ℝ) := by
  have hp : 0 < ((a-1:ℕ):ℝ) := Nat.cast_pos.mpr (by omega)
  have hl : ((a-1:ℕ):ℝ) ≤ a := Nat.cast_le.mpr (by omega)
  have hu : (a:ℝ) ≤ ((a-1:ℕ):ℝ)*2 := by exact_mod_cast (show a ≤ (a-1)*2 by omega)
  refine ⟨sub_le_iff_le_add.mpr ?_, Real.log_le_log hp hl⟩
  rw [← Real.log_mul hp.ne' two_ne_zero]
  exact Real.log_le_log (hp.trans_le hl) hu

theorem count_scaled :
    ∃ c : ℝ, 0 < c ∧ ∀ (N : ℕ → ℕ) (r : ℝ), 0 < r →
      Tendsto (fun n : ℕ => (N n : ℝ) / (n:ℝ)^2) atTop (nhds r) →
      Tendsto (fun n : ℕ => Real.log (count (N n) : ℝ) / n) atTop (nhds (c * Real.sqrt r)) ∧
      Tendsto (fun n : ℕ => Real.log ((count (N n)-1:ℕ):ℝ) / n) atTop (nhds (c * Real.sqrt r)) := by
  obtain ⟨c, hc, hlim⟩ := count_limit
  refine ⟨c, hc, fun N r hr h => ?_⟩
  have hN := quadratic_atTop hr h
  have hp := hN.eventually (eventually_gt_atTop (0:ℕ))
  have hl : Tendsto (fun n : ℕ => Real.log (count (N n) : ℝ) / n) atTop (nhds (c * Real.sqrt r)) := by
    refine ((hlim.comp hN).mul h.sqrt).congr' ?_
    filter_upwards [hp] with n hn
    have he : Real.sqrt (N n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
    rw [Function.comp_apply, Real.sqrt_div (Nat.cast_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _),
      ← mul_div_assoc, div_mul_cancel₀ _ he]
  have hu := hl.sub (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2))
  rw [sub_zero] at hu
  have hb : ∀ᶠ n in atTop, 2 ≤ count (N n) := hp.mono fun n hn => count_one ▸ count_mono hn
  refine ⟨hl, tendsto_of_tendsto_of_tendsto_of_le_of_le' hu hl ?_ ?_⟩
  · filter_upwards [hb] with n hn
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (delete_one hn).1 (Nat.cast_nonneg _)
  filter_upwards [hb] with n hn
  exact div_le_div_of_nonneg_right (delete_one hn).2 (Nat.cast_nonneg _)

end ZilberPink.Spectrum.Fermion
