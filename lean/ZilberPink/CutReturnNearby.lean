import ZilberPink.CutReturnPackets
import ZilberPink.RegionNearBox
import ZilberPink.ReachableBall

/-!
# Fine returns after cutting near an exponent-zero tuple
-/

/-!
## Exponent-zero neighborhoods described by low strict inequalities
-/

namespace ZilberPink.Precision.RegionNear

open Set Metric Filter Coordinates Separation Locus
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x : ℕ → Vec n} (hu : Tendsto u (L : Filter ℕ) atTop)

include hu in
theorem exists_moderate_bits (hm : ∀ i, Moderate L u 0 (fun a => x a i)) :
    ∃ b : ℕ → ℕ, Subpower L b u ∧ ∀ a, ‖x a‖ ≤ (2:ℝ)^b a := by
  let f := fun a => max 1 ‖x a‖
  have hpos a : 0 < f a := zero_lt_one.trans_le (le_max_left ..)
  let d := fun a => ⌈Real.log (f a)⌉₊
  have hd : Subpower L d u := by
    apply (subpower_iff_rpow hu).mpr
    intro ε he
    filter_upwards [eventually_all.mpr (fun i => hm i _ (half_pos he)),
      (tendsto_fineScale hu (half_pos he)).eventually (eventually_ge_atTop 2),
      hu.eventually (eventually_ge_atTop 1)] with a ha hs hp
    let r := (u a:ℝ)^(ε/2)
    change 2 ≤ r at hs
    have hb : f a ≤ Real.exp r :=
      max_le (Real.one_le_exp (by linarith)) ((pi_norm_le_iff_of_nonneg (Real.exp_pos _).le).mpr ha)
    have hl : Real.log (f a) ≤ r := (Real.log_le_iff_le_exp (hpos a)).mpr hb
    have hh : (d a:ℝ) < Real.log (f a) + 1 := Nat.ceil_lt_add_one (Real.log_nonneg (le_max_left ..))
    have heq : (u a:ℝ)^ε = r*r := by
      dsimp only [r]
      rw [← Real.rpow_add (by exact_mod_cast hp : (0:ℝ) < u a),add_halves]
    rw [heq]
    nlinarith only [hs,hl,hh]
  refine ⟨fun a => 2*d a,(subpower_const hu 2).mul hd,fun a => ?_⟩
  calc
    _ ≤ f a := le_max_right ..
    _ ≤ Real.exp (d a:ℝ) := (Real.log_le_iff_le_exp (hpos a)).mp (Nat.le_ceil _)
    _ = Real.exp 1 ^ d a := by rw [← Real.exp_nat_mul,mul_one]
    _ ≤ ((2:ℝ)^2)^d a := pow_le_pow_left₀ (by positivity) (by linarith only [Real.exp_one_lt_three]) _
    _ = _ := (pow_mul ..).symm

include hu in
theorem exists_low_region (hm : ∀ i, Moderate L u 0 (fun a => x a i)) {k : ℕ → ℕ} (hk : Subpower L k u)
    {P : ℕ → Finset (JetRing (n+n))} (hP : LowHeightList L u P) (hx : ∀ᶠ a in (L : Filter ℕ), x a ∈ positive (P a)) :
    ∃ Q : ℕ → Finset (JetRing (n+n)), LowHeightList L u Q ∧
      ∀ᶠ a in (L : Filter ℕ), x a ∈ positive (Q a) ∧ positive (Q a) ⊆ positive (P a) ∩ ball (x a) ((2:ℝ)^k a)⁻¹ := by
  classical
  obtain ⟨b,hb,hh⟩ := exists_moderate_bits hu hm
  obtain ⟨d,hd,ht⟩ := hP.exists_budget
  let s := fun a => max (b a) (k a)
  have hs : Subpower L s u := hb.max hk
  let r := fun a => Module.finrank ℚ Gaussian.field + 3*(s a+3)+1
  have hr : Subpower L r u :=
    ((subpower_const hu _).add hu ((subpower_const hu 3).mul (hs.add hu (subpower_const hu 3)))).add hu (subpower_const hu 1)
  let Q := fun a => P a ∪ box (s a) (x a)
  refine ⟨Q,lowHeightList_of_tests hu (hd.max hr) ?_,?_⟩
  · filter_upwards [ht] with a ha p hp
    rcases Finset.mem_union.mp hp with h | h
    · exact tests_mono _ (le_max_left ..) (ha p h)
    have hsize := (hh a).trans (pow_le_pow_right₀ (by norm_num) (le_max_left (b a) (k a)))
    exact tests_mono _ (le_max_right ..) (box_tests _ hsize _ h)
  filter_upwards [hx] with a hx
  refine ⟨fun f hf => (Finset.mem_union.mp hf).elim (hx f) (mem_box _ _ f),fun w hw => ?_⟩
  have hp := box_subset (s a) (x a) (fun f hf => hw f (Finset.mem_union_right _ hf))
  exact ⟨fun p hp => hw p (Finset.mem_union_left _ hp),ball_subset_ball
    (inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (le_max_right ..))) hp⟩

end
end ZilberPink.Precision.RegionNear

/-! ## Nearby returns after cutting -/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}

open SheetReturns Set MvPolynomial RealSampling
variable {m : ℕ} {V : Set (Vec m)} {E : CoeffField} (N : MaximalSystem L u x) (ι : Fin m → Fin n)
    {P : ℕ → Finset (JetRing (n+n))}

theorem cut_returns_nearby [NumberField E] (hV : ArithmeticPiece E V)
    (hx : ∀ᶠ a in (L : Filter ℕ), x a ∘ ι ∈ V) (hu : Tendsto u (L : Filter ℕ) atTop)
    (hP : LowHeightList L u P) (hpos : ∀ᶠ a in (L : Filter ℕ), x a ∈ positive (P a))
    (hm : ∀ i, Moderate L u 0 (fun a => x a i)) {k : ℕ → ℕ} (hk : Subpower L k u) :
    ∃ Q : ℕ → Finset (JetRing (n+n)), LowHeightList L u Q ∧
      (∀ᶠ a in (L : Filter ℕ), x a ∈ positive (Q a) ∧ positive (Q a) ⊆ positive (P a) ∩ ball (x a) ((2:ℝ)^k a)⁻¹) ∧
      N.CutPackets ι E V Q := by
  obtain ⟨Q,hQ,hsub⟩ := RegionNear.exists_low_region hu hm hk hP hpos
  exact ⟨Q,hQ,hsub,N.cut_returns ι hV hx hu hQ (hsub.mono fun _ h => h.1)⟩

end
end ZilberPink.Precision.Locus.MaximalSystem
