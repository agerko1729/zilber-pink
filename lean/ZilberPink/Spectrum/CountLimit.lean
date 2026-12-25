import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import ZilberPink.Spectrum.GeometricBounds

/-!
# Supremal values in each degree

Repeat a sector of fixed degree and fill the bounded remainder
with copies of a degree-one sector. This gives Fekete's limit
without requiring any of the suprema to be attained.
-/

namespace ZilberPink.Spectrum
open Filter Set
variable {I : Type*} (p : I → ℕ) (v : I → ℝ)

theorem maxima_limit (hp : ∀ i, 0 < p i) (one : ∃ i, p i = 1) (hb : BddAbove (range v))
    (add : ∀ i j, ∃ k, p k = p i + p j ∧ (p i : ℝ)*v i + (p j : ℝ)*v j ≤ (p k : ℝ)*v k) :
    Tendsto (fun n : ℕ => sSup (v '' {i | p i = n})) atTop (nhds (sSup (range v))) := by
  have copies (i j : I) (q : ℕ) :
      ∃ k, p k = p i + q * p j ∧ (p i : ℝ)*v i + q*((p j : ℝ)*v j) ≤ (p k : ℝ)*v k := by
    induction q with
    | zero => exact ⟨i, by simp, by simp⟩
    | succ q ih =>
      obtain ⟨k, hk, hl⟩ := ih
      obtain ⟨l, he, hu⟩ := add k j
      refine ⟨l, by rw [he, hk, Nat.succ_mul, add_assoc], ?_⟩
      rw [Nat.cast_succ]
      linarith only [hl, hu]
  obtain ⟨j, hj⟩ := one
  have lower (i : I) (n : ℕ) (hn : p i ≤ n) :
      ∃ l, p l = n ∧ (n:ℝ)*v i ≤ n*v l + (p i : ℝ)*|v i-v j| := by
    let q := (n - p i) / p i
    let r := (n - p i) % p i
    have he : p i + q * p i + r = n := by
      rw [add_assoc, mul_comm q, show p i * q + r = n - p i from Nat.div_add_mod _ _]
      omega
    obtain ⟨k, hk, hl⟩ := copies i i q
    obtain ⟨l, hm, hu⟩ := copies k j r
    rw [hk, hj, mul_one, he] at hm
    rw [hm, hj, Nat.cast_one, one_mul] at hu
    have hr : (r:ℝ)*(v i-v j) ≤ (p i : ℝ)*|v i-v j| :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg r)).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.mod_lt _ (hp i)).le) (abs_nonneg _))
    refine ⟨l, hm, ?_⟩
    have hsum : (n:ℝ)*v i = (p i : ℝ)*v i + q*((p i : ℝ)*v i) + r*v i := by
      rw [← he, Nat.cast_add, Nat.cast_add, Nat.cast_mul]
      ring
    linarith only [hsum, hl, hu, hr]
  have hne : (range v).Nonempty := ⟨v j, j, rfl⟩
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun b hb' => ?_⟩
  · obtain ⟨_, ⟨i, rfl⟩, hi⟩ := exists_lt_of_lt_csSup hne ha
    obtain ⟨m, hm⟩ := exists_nat_gt ((p i : ℝ)*|v i-v j| / (v i-a))
    filter_upwards [eventually_ge_atTop (p i), eventually_ge_atTop m] with n hn hm'
    obtain ⟨l, hl, hh⟩ := lower i n hn
    have ht := (div_lt_iff₀ (sub_pos.mpr hi)).mp (hm.trans_le (Nat.cast_le.mpr hm'))
    have hu : (n:ℝ)*a < n*v l := by linarith only [hh, ht]
    exact (lt_of_mul_lt_mul_left hu (Nat.cast_nonneg n)).trans_le
      (le_csSup (hb.mono (image_subset_range _ _)) ⟨l, hl, rfl⟩)
  filter_upwards [eventually_ge_atTop (p j)] with n hn
  obtain ⟨l, hl, _⟩ := lower j n hn
  refine lt_of_le_of_lt (csSup_le ⟨v l, l, hl, rfl⟩ ?_) hb'
  rintro _ ⟨i, _, rfl⟩
  exact le_csSup hb (mem_range_self i)

end ZilberPink.Spectrum

/-!
## Limit of the best geometric sector values

At fixed hub position, joining two nonzero sectors produces
another nonzero sector. Its price before division by the length
dominates the sum of their prices, and its score is additive.
-/

namespace ZilberPink.Spectrum.Placement
open Thermal Thermal.Matrices Tensor
noncomputable section
variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {X K : Type*} [NormedAddCommGroup X] [Field K] [NumberField K]
  {W : Config X → ℝ} (F : ModularFamily K W)
  (hW : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
variable {q d l : ℕ} (D : κ → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
  (e : (∀ i, D i) ≃ Fin d) (T : Matrix (Index q d) (Index l d) K)
  (σ : K →+* ℂ) (P : Pivots (T.map σ)) (A : Placement κ X)

include hW hd P in
theorem sector_limit (a : ℝ) (s : Fin l → ℝ) :
    let v := fun i => A.value F D e T σ a i + i.meanScore s - a*(Real.log d+Real.log q)
    Filter.Tendsto (fun n : ℕ => sSup (v '' {i | i.p = n})) Filter.atTop (nhds (sSup (Set.range v))) := by
  let c := a*(Real.log d+Real.log q)
  let v := fun i => A.value F D e T σ a i + i.meanScore s - c
  apply maxima_limit Slice.p v (fun i => i.pos) ⟨P.slice Nat.zero_lt_one (fun _ => ⟨0, P.row⟩), rfl⟩
  · obtain ⟨b, hb⟩ := A.value_upper F hW hd D e T σ P a s
    exact ⟨b-c, by rintro _ ⟨i, rfl⟩; exact sub_le_sub_right (hb i) c⟩
  let C := A.config a
  let f : Tensor (Option κ) K →+* ℝ := F.eval C
  have hf : MonotoneMap (· ≤ ·) f := fun _ _ h => F.mono C _ _ (blocked_of_le h)
  let B (i : Slice (T.map σ)) := ofRaw (Raw.cloud D e T i.x)
  have hp (i : Slice (T.map σ)) : 0 < f (B i) := by
    have h := (Raw.cloud_nonzero_iff D e T i.x σ).mpr i.ne
    exact zero_lt_one.trans_le (by simpa [B] using hf _ _ (bounded.one h))
  have he (i : Slice (T.map σ)) :
      (i.p:ℝ)*v i = W C * Real.log (f (B i)) + score s i.x - i.p*c := by
    simp only [v, value, Slice.meanScore, mul_sub, mul_add, mul_div_cancel₀ _ i.real_pos.ne']
    rfl
  intro i j
  let b := countsJoin i.x j.x
  let Z := ofRaw (Raw.cloud D e T b)
  have hh : f (B i) * f (B j) ≤ f Z := by
    rw [← map_mul]
    exact hf _ _ (restricts.mpr (Raw.cloud_join D e T i.x j.x))
  have hn : Z ≠ 0 := by
    intro h
    rw [h, map_zero] at hh
    exact (mul_pos (hp i) (hp j)).not_ge hh
  let k : Slice (T.map σ) :=
    ⟨i.p+j.p, Nat.add_pos_left i.pos _, b, (Raw.cloud_nonzero_iff D e T b σ).mp hn⟩
  have hg := mul_le_mul_of_nonneg_left (Real.log_le_log (mul_pos (hp i) (hp j)) hh) (hW C)
  rw [Real.log_mul (hp i).ne' (hp j).ne', mul_add] at hg
  refine ⟨k, rfl, ?_⟩
  rw [he, he, he, show B k = Z from rfl, show score s k.x = _ from score_join s i.x j.x,
    show k.p = i.p+j.p from rfl, Nat.cast_add, add_mul]
  linarith only [hg]

end
end ZilberPink.Spectrum.Placement
