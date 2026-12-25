import ZilberPink.Spectrum.Homogeneity
import ZilberPink.Spectrum.Cloud

/-!
# Positions of the hub and synchronized column flags

The cloud is fixed. Each ordinary wire is at least as long as
the hub parameter, and moving the hub costs at most the change
of parameter. The vertical cloud in the complex plane is one
such placement.
-/

namespace ZilberPink.Spectrum
open Thermal Thermal.Matrices Tensor
noncomputable section
variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {X K : Type*} [NormedAddCommGroup X] [Field K] [NumberField K]
  {W : Config X → ℝ} (F : ModularFamily K W)
  (hW : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)

structure Placement (ι X : Type*) [PseudoMetricSpace X] where
  hub : ℝ → X
  cloud : ι → X
  move : ∀ a b, 0 < a → a ≤ b → dist (hub a) (hub b) ≤ b - a
  far : ∀ a i, 0 < a → a ≤ dist (hub a) (cloud i)

namespace Placement

def plane (h : κ → ℝ) : Placement κ ℂ where
  hub a := a
  cloud i := ⟨0, h i⟩
  move a b _ hab := by simp [dist_eq_norm, ← Complex.ofReal_sub, abs_of_nonpos (sub_nonpos.mpr hab)]
  far a i ha := by
    simpa [dist_eq_norm, abs_of_pos ha] using Complex.abs_re_le_norm ((a:ℂ) - (⟨0, h i⟩:ℂ))

variable (A : Placement κ X)
def site (a : ℝ) : Option κ → X := Option.rec (A.hub a) A.cloud
abbrev config (a : ℝ) := Config.of (A.site a)

include F hW hd in
theorem width_lower (a : ℝ) (ha : 0 < a) : a ≤ W (A.config a) := by
  let j := Classical.arbitrary κ
  have h := F.pair_le (A.config a) (hW _) none (some j)
  rw [hd] at h
  exact (A.far a j ha).trans h

include hW hd in
theorem hub_move {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (B : Raw (Option κ) K) :
    F.prices (A.config b) (ofRaw B) ≤ F.prices (A.config a) (ofRaw B) +
      (b-a)*Real.log (Fintype.card (B.site none)) := by
  have h := F.transport hW B (A.site a) (A.site b)
  simp only [hd, Fintype.sum_option, site, dist_self, zero_mul, Finset.sum_const_zero, add_zero] at h
  have hp : 0 ≤ Real.log (Fintype.card (B.site none)) := Real.log_natCast_nonneg _
  have hl := mul_le_mul_of_nonneg_right (A.move a b ha hab) hp
  rw [abs_sub_comm] at h
  exact sub_le_iff_le_add'.mp ((le_of_abs_le h).trans hl)

end Placement

end
end ZilberPink.Spectrum

/-! ## Lower bound for independent wires carrying a shared label -/

namespace ZilberPink.Spectrum
open Thermal Thermal.Matrices Tensor
noncomputable section
variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {X K : Type*} [NormedAddCommGroup X] [Field K] [NumberField K]
  {W : Config X → ℝ} (F : ModularFamily K W)
  (hW : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
variable {q d l : ℕ} (D : κ → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
  (e : (∀ i, D i) ≃ Fin d) (T : Matrix (Index q d) (Index l d) K)
  (σ : K →+* ℂ) (P : Pivots (T.map σ)) (A : Placement κ X)

include F hW hd in
theorem Placement.star_price (a : ℝ) (ha : 0 < a) (m : ℕ) (hm : 0 < m) :
    a * (Real.log m + ∑ i, Real.log (Fintype.card (D i))) ≤
      F.prices (A.config a) (ofRaw ((Raw.diagonal m).times (Raw.star D))) := by
  let C := A.config a
  let f : Tensor (Option κ) K →+* ℝ := F.eval C
  have hf : MonotoneMap (· ≤ ·) f := fun _ _ h => F.mono C _ _ (blocked_of_le h)
  have pos : 0 < f (ofRaw (Raw.star D)) :=
    zero_lt_one.trans_le (by simpa using hf _ _ (bounded.one (Raw.star_ne D)))
  change _ ≤ W C * Real.log (f (ofRaw ((Raw.diagonal m).times (Raw.star D))))
  rw [times, diagonal, map_mul, map_natCast, Real.log_mul (Nat.cast_ne_zero.mpr hm.ne') pos.ne',
    Raw.star_value D f hf, mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add (mul_le_mul_of_nonneg_right (A.width_lower F hW hd a ha) (Real.log_natCast_nonneg m))
    (Finset.sum_le_sum fun i _ => ?_)
  have h := F.pair_width C none (some i)
  rw [hd] at h
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((A.far a i ha).trans_eq h) (Real.log_natCast_nonneg _)

omit [Nonempty κ] in
include e in
theorem cloud_log_dim : ∑ i, Real.log (Fintype.card (D i)) = Real.log d := by
  have he := Fintype.card_congr e
  rw [Fintype.card_pi, Fintype.card_fin] at he
  rw [← he, Nat.cast_prod, Real.log_prod]
  exact fun i _ => Nat.cast_ne_zero.mpr Fintype.card_pos.ne'

end
end ZilberPink.Spectrum

/-!
## Geometric evaluations of matrix sectors

The per-copy value uses the placed arithmetic sector before
scoring. The row and flag dimensions grow exponentially in the
sector length. Division by the length gives uniform bounds.
-/

namespace ZilberPink.Spectrum
open Thermal Thermal.Matrices Tensor
noncomputable section
variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {X K : Type*} [NormedAddCommGroup X] [Field K] [NumberField K]
  {W : Config X → ℝ} (F : ModularFamily K W)
  (hW : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
variable {q d l : ℕ} (D : κ → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
  (e : (∀ i, D i) ≃ Fin d) (T : Matrix (Index q d) (Index l d) K)
  (σ : K →+* ℂ) (P : Pivots (T.map σ)) (A : Placement κ X)

namespace Placement

def value (a : ℝ) (i : Slice (T.map σ)) : ℝ :=
  F.prices (A.config a) (ofRaw (Raw.cloud D e T i.x)) / i.p

include hW hd P in
omit [∀ i, Nonempty (D i)] in
theorem value_hub {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (i : Slice (T.map σ)) :
    A.value F D e T σ b i ≤ A.value F D e T σ a i + (b-a)*(Real.log d + Real.log q) := by
  have h := A.hub_move F hW hd ha hab (Raw.cloud D e T i.x)
  change _ ≤ _ + (b-a)*Real.log (Fintype.card (Fin i.p → Index q d)) at h
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_mul, Real.log_pow, Real.log_mul (Nat.cast_ne_zero.mpr P.row.ne')
      (Nat.cast_ne_zero.mpr P.dim.ne')] at h
  rw [value, value, div_le_iff₀ i.real_pos, add_mul, div_mul_cancel₀ _ i.real_pos.ne']
  exact h.trans_eq (by ring)

include hW hd P in
theorem value_bound (a : ℝ) (i : Slice (T.map σ)) :
    A.value F D e T σ a i ≤ ∑ j, dist (A.cloud j) (A.hub a) *
      (Real.log l + Real.log (Fintype.card (D j))) := by
  have hl : 0 < l := lt_of_le_of_lt (Nat.zero_le _) (P.label ⟨0, P.row⟩).isLt
  have ht := F.transport hW (Raw.cloud D e T i.x) (A.site a) (fun _ => A.hub a)
  rw [F.coincident hd, sub_zero] at ht
  simp only [hd, Fintype.sum_option, site, dist_self, zero_mul, zero_add] at ht
  apply (div_le_iff₀ i.real_pos).mpr
  rw [Finset.sum_mul]
  refine (le_of_abs_le ht).trans_eq (Finset.sum_congr rfl fun j _ => ?_)
  change dist _ _ * Real.log (Fintype.card (Word i.p l × (Fin i.p → D j))) = _
  simp only [Word, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow]
  rw [Real.log_mul (by positivity : (l:ℝ)^i.p ≠ 0)
    (by positivity : (Fintype.card (D j):ℝ)^i.p ≠ 0), Real.log_pow, Real.log_pow]
  ring

end Placement

end
end ZilberPink.Spectrum

/-!
## Pivot lower bound for the geometric evaluations

The number of pivot words pays the shared-label cost. Ordinary
indices of the powers pay the sum of the wire costs. Neither
calculation uses a probability law on local functionals.
-/

namespace ZilberPink.Spectrum
open Thermal Thermal.Matrices Tensor
noncomputable section
variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {X K : Type*} [NormedAddCommGroup X] [Field K] [NumberField K]
  {W : Config X → ℝ} (F : ModularFamily K W)
  (hW : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)
variable {q d l : ℕ} (D : κ → Type) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
  (e : (∀ i, D i) ≃ Fin d) (T : Matrix (Index q d) (Index l d) K)
  (σ : K →+* ℂ) (P : Pivots (T.map σ)) (A : Placement κ X)

namespace Placement
include hW hd

theorem value_pivot (a : ℝ) (ha : 0 < a) (p : ℕ) (hp : 0 < p) (v : Word p q) :
    a * (Real.log d + Real.log (multiplicity (count v))/p) ≤ A.value F D e T σ a (P.slice hp v) := by
  let m := Thermal.multiplicity (count v)
  have hm : 0 < m := Finset.card_pos.mpr ⟨v, by simp⟩
  have h := A.star_price F hW hd (fun j => Fin p → D j) a ha m hm
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.log_pow,
    ← Finset.mul_sum, cloud_log_dim D e] at h
  let C := A.config a
  let f : Tensor (Option κ) K →+* ℝ := F.eval C
  have hf : MonotoneMap (· ≤ ·) f := fun _ _ hx => F.mono C _ _ (blocked_of_le hx)
  have he := log_mono f hf (restricts.mpr (Raw.cloud_pivot D e T σ P v))
  have hu := h.trans (mul_le_mul_of_nonneg_left he (hW C))
  apply (le_div_iff₀ (Nat.cast_pos.mpr hp)).mpr
  refine le_trans ?_ hu
  dsimp only [m, Pivots.slice]
  rw [mul_assoc, add_mul, div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne')]
  exact le_of_eq (by ring)

omit hW hd in
private theorem mean_le {M : Mat q d l} (i : Slice M) (s : Fin l → ℝ) (b : ℝ) (h : ∀ j, s j ≤ b) :
    i.meanScore s ≤ b := by
  have hw : ∃ w, count w = i.x := by
    by_contra! hn
    refine i.ne ?_
    ext u v
    simp [sector, projection, hn]
  obtain ⟨w, hw⟩ := hw
  rw [Slice.meanScore, ← hw, score_count, div_le_iff₀ i.real_pos]
  simpa [mul_comm] using Finset.sum_le_sum (s := Finset.univ) (fun j _ => h (w j))

include P in
theorem value_upper (a : ℝ) (s : Fin l → ℝ) :
    ∃ c, ∀ i, A.value F D e T σ a i + i.meanScore s ≤ c := by
  obtain ⟨b, hb⟩ := (Set.finite_range s).bddAbove
  exact ⟨_, fun i => add_le_add (A.value_bound F hW hd D e T σ P a i)
    (mean_le i s b (fun j => hb (Set.mem_range_self j)))⟩

/-- The geometric part of the constant-matrix estimate has a finite
limit as the hub recedes. A modular family at the stated distances is
required. This claim needs no archimedean or finite local prices. -/
theorem value_limit (s : Fin l → ℝ) (b : ℝ) (hb : ∀ i, b ≤ s (P.label i)) :
    ∃ E : ℝ, b ≤ E ∧ Filter.Tendsto (fun a =>
      sSup (Set.range (fun i => A.value F D e T σ a i + i.meanScore s - a*(Real.log d+Real.log q))))
      Filter.atTop (nhds E) := by
  let B : Thermal.Spectrum (Slice (T.map σ)) :=
    { gamma := fun a i => A.value F D e T σ a i + i.meanScore s - a*(Real.log d+Real.log q)
      hub := by
        intro x y hx hxy i
        linarith only [A.value_hub F hW hd D e T σ P hx hxy i]
      upper := by
        intro a _
        obtain ⟨c, hc⟩ := A.value_upper F hW hd D e T σ P a s
        exact ⟨_, by rintro _ ⟨i, rfl⟩; exact sub_le_sub_right (hc i) _⟩
      floor := b
      lower := P.floor hb (A.value_pivot F hW hd D e T σ P) }
  exact ⟨B.center, B.floor_le, B.tendsto_center⟩

end Placement

end
end ZilberPink.Spectrum
