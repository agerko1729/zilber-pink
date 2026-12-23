import Mathlib.Algebra.Ring.GeomSum
import ZilberPink.MovingTestLimit
import ZilberPink.PlaneVariationAtlas
import ZilberPink.InertiaMeridian
import ZilberPink.YPLine
import ZilberPink.ZEClass

/-!
# Rank and nilpotence bounds for local monodromy
-/

/-!
## The peripheral logarithm in Hodge coordinates

The split limit supplies a raising operator and a Jordan grading.
Conjugating the nilpotent by the exponential of the raising operator
eliminates its diagonal and upper Hodge bands.
-/

namespace ZilberPink.Coordinates.SplitLimit

open Matrix WeightEstimate HodgeMinors
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B N : Mat r}
    (D : Chains N) (h : Relations w a Q B N D.Y)

include h

private theorem Relations.lower_raise : comm N (sharp w a B N) = -D.Y := by
  have he := h.balance
  rw [h.self D, show comm D.Y D.Y = 0 by simp [comm], zero_add] at he
  apply smul_right_injective (Mat r) (by norm_num : (4:ℂ) ≠ 0)
  dsimp only
  rw [he]
  module

private theorem Relations.rotated :
    N * phase (sharp w a B N) (-Complex.I) =
      phase (sharp w a B N) (-Complex.I) * (N + Complex.I • D.Y + sharp w a B N) := by
  let E := sharp w a B N
  have h₂ : comm (-D.Y) E = (2:ℂ) • (-E) := by
    rw [show comm (-D.Y) E = -comm D.Y E by simp [comm, sub_eq_add_neg, add_comm]]
    rw [show comm D.Y E = (2:ℂ) • E from h.raise D, smul_neg]
  have h₃ : comm (-E) E = 0 := by simp [comm]
  rw [phase_comm (h.lower_raise D) h₂ h₃]
  simp [E, Complex.I_sq]

private theorem Relations.rotated_entries (i j : Fin r) (hn : a i + 1 ≠ a j) :
    entries B (N + Complex.I • D.Y + sharp w a B N) i j = 0 := by
  have hband (e : a i + 1 < a j ∨ a j + 1 < a i) :
      entries B N i j = 0 ∧ entries B D.Y i j = 0 := by
    rcases e with e|e
    · obtain ⟨hy, hz⟩ := h.below (show a i < a j by omega)
      exact ⟨hz e, by rw [hy, hz e, mul_zero]⟩
    obtain ⟨hy, hz⟩ := h.above (show a j < a i by omega)
    exact ⟨hz e, by rw [hy, hz e, mul_zero]⟩
  simp only [entries_add, entries_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  rw [entries_sharp_band h.pol.basis N i j (fun e => (hband e).1)]
  rcases lt_trichotomy (a i) (a j) with lt|eq|gt
  · obtain ⟨hx, hy⟩ := hband (Or.inl (by omega))
    simp [hx, hy]
  · have hh := entries_sharp_band (w := w) h.pol.basis D.Y i j (fun e => (hband e).2)
    rw [h.self D, if_pos eq] at hh
    have hz : entries B D.Y i j = 0 := by linear_combination hh / 2
    simp [eq, hz]
  rw [if_neg gt.ne', (h.above gt).1]
  linear_combination 2 * entries B N i j * Complex.I_mul_I

/-- The nilpotent is similar to a map lowering each Hodge index by
exactly one. The witnessing basis can differ from the split Hodge basis. -/
theorem Relations.exists_lowering :
    ∃ S L : Mat r, S.det ≠ 0 ∧ N*S = S*L ∧ ∀ i j, a i + 1 ≠ a j → L i j = 0 := by
  let U := phase (sharp w a B N) (-Complex.I)
  let T := N + Complex.I • D.Y + sharp w a B N
  refine ⟨U*B, entries B T, ?_, ?_, h.rotated_entries D⟩
  · rw [det_mul]
    exact mul_ne_zero (phase_det _ _) h.pol.basis
  rw [←mul_assoc, show N*U = U*T from h.rotated D]
  simp only [entries, mul_assoc, mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr h.pol.basis)]

end
end ZilberPink.Coordinates.SplitLimit

/-!
## Rank bounds in each Hodge interval

A matrix lowering every index by at least n has rank at most
the number of indices outside any prescribed interval of n
consecutive integers. This applies simultaneously to all powers
of a peripheral logarithm.
-/

namespace ZilberPink.Coordinates.Width

open Matrix Finset
noncomputable section

variable {r : ℕ} {a : Fin r → ℤ} {S L M : Mat r}

def count (a : Fin r → ℤ) (p : ℤ) (n : ℕ) :=
  (Finset.univ.filter fun i => p ≤ a i ∧ a i < p + n).card

@[simp] theorem count_one (a : Fin r → ℤ) (p : ℤ) :
    count a p 1 = (Finset.univ.filter fun i => a i = p).card := by
  unfold count
  congr 1
  ext
  simp only [mem_filter, mem_univ, true_and, Nat.cast_one]
  omega

def Bounds (a : Fin r → ℤ) (M : Mat r) : Prop :=
  ∀ n p, (M^n).rank + count a p n ≤ r

private theorem zero_of_rank (h : M.rank = 0) : M = 0 := by
  rw [rank_eq_finrank_span_cols, Submodule.finrank_eq_zero] at h
  ext i j
  have hm : M.col j ∈ Submodule.span ℂ (Set.range M.col) := Submodule.subset_span ⟨j, rfl⟩
  rw [h, Submodule.mem_bot] at hm
  exact congrFun hm i

theorem Bounds.pow_eq_zero (h : Bounds a M) {p : ℤ} {n : ℕ} (ha : ∀ i, p ≤ a i ∧ a i < p+n) :
    M^n = 0 := by
  have ht : count a p n = r := by simp [count, ha]
  apply zero_of_rank
  have hh := h n p
  omega

theorem Bounds.rank (h : Bounds a M) (p : ℤ) :
    M.rank + (Finset.univ.filter fun i => a i = p).card ≤ r := by simpa using h 1 p

theorem Bounds.similar (h : Bounds a L) (hs : S.det ≠ 0) (he : M*S = S*L) : Bounds a M := by
  intro n p
  have ht := (show SemiconjBy S L M from he.symm).pow_right n
  have hh := congrArg Matrix.rank (show S * L^n = M^n * S from ht)
  rw [rank_mul_eq_right_of_isUnit_det S _ (isUnit_iff_ne_zero.mpr hs),
    rank_mul_eq_left_of_isUnit_det S _ (isUnit_iff_ne_zero.mpr hs)] at hh
  rw [←hh]; exact h n p

theorem Bounds.mul_right (h : Bounds a M) (he : Commute M S) : Bounds a (M*S) := by
  intro n p
  rw [he.mul_pow]
  exact (Nat.add_le_add_right (rank_mul_le_left ..) _).trans (h n p)

private theorem lowering_power (h : ∀ i j, a i + 1 ≠ a j → L i j = 0) (n : ℕ) :
    ∀ i j, a i + n ≠ a j → (L^n) i j = 0 := by
  induction n with
  | zero =>
    intro i j hn
    have hij : i ≠ j := fun h => hn (by simp [h])
    simp [hij]
  | succ n ih =>
    intro i j hn
    rw [pow_succ, Matrix.mul_apply]
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : a i + n = a k
    · rw [h k j (by omega), mul_zero]
    · rw [ih _ _ hk, zero_mul]

private theorem bound_interval (n : ℕ) (p : ℤ) (h : ∀ i j, a j < a i + n → M i j = 0) :
    M.rank + count a p n ≤ r := by
  classical
  let S := Finset.univ.filter fun i => ¬ (p ≤ a i ∧ a i < p+n)
  let B : Matrix (Fin r) S ℂ := fun i j => if a j.val < p then (1 : Mat r) i j else M i j
  let U := Submodule.span ℂ (Set.range B.col)
  have hu : Submodule.span ℂ (Set.range M.col) ≤ U := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    by_cases hj : a j < p+n
    · have he : M.col j = ∑ i : Fin r, M i j • (1 : Mat r).col i := by
        ext k
        simp [Finset.sum_apply, Matrix.col, one_apply]
      rw [he]
      apply U.sum_mem
      intro i _
      by_cases hi : a i < p
      · have ht : i ∈ S := mem_filter.mpr ⟨mem_univ _, by omega⟩
        have he' : B.col ⟨i, ht⟩ = (1 : Mat r).col i := by ext k; exact if_pos hi
        exact U.smul_mem _ (Submodule.subset_span ⟨⟨i, ht⟩, he'⟩)
      rw [h i j (by omega), zero_smul]; exact U.zero_mem
    have ht : j ∈ S := mem_filter.mpr ⟨mem_univ _, by omega⟩
    have he : B.col ⟨j, ht⟩ = M.col j := by ext k; exact if_neg (by omega : ¬ a j < p)
    exact Submodule.subset_span ⟨⟨j, ht⟩, he⟩
  have hk : M.rank ≤ B.rank := by
    rw [rank_eq_finrank_span_cols, rank_eq_finrank_span_cols]
    exact Submodule.finrank_mono hu
  have ht : B.rank ≤ S.card := by simpa using B.rank_le_card_width
  have hs : count a p n + S.card = r := by
    simpa only [card_univ, Fintype.card_fin] using
      (card_filter_add_card_filter_not (s := Finset.univ) (fun i => p ≤ a i ∧ a i < p+n))
  omega

theorem bounds_of_lowering (h : ∀ i j, a i + 1 ≠ a j → L i j = 0) : Bounds a L :=
  fun n p => bound_interval n p fun i j hl => lowering_power h n i j hl.ne'

end
end ZilberPink.Coordinates.Width

/-!
## Passing between peripheral powers

The exponential minus identity is the logarithm times a commuting
factor. For a unipotent matrix the geometric sum for every positive
exponent is invertible, so taking a power loses no rank information.
-/

namespace ZilberPink.Coordinates.Width

open Matrix Finset NormedSpace
open scoped Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {a : Fin r → ℤ} {M S T : Mat r}

theorem Bounds.neg (h : Bounds a M) : Bounds a (-M) := by
  simpa only [mul_neg, mul_one] using h.mul_right (Commute.one_right M).neg_right

theorem Bounds.exp_sub_one (h : Bounds a M) (hn : IsNilpotent M) : Bounds a (exp M - 1) := by
  obtain ⟨k, hk⟩ := hn
  let B := ∑ n ∈ range k, ((n+1).factorial : ℂ)⁻¹ • M ^ n
  have he : exp M = ∑ n ∈ range (k+1), (n.factorial : ℂ)⁻¹ • M ^ n := by
    rw [exp_eq_tsum ℂ]
    apply tsum_eq_sum
    intro n hn
    rw [mem_range] at hn
    rw [pow_eq_zero_of_le (by omega : k ≤ n) hk, smul_zero]
  have hh : exp M - 1 = M * B := by
    rw [he, sum_range_succ', Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_smul, add_sub_cancel_right]
    simp only [B, mul_sum, mul_smul_comm, pow_succ']
  rw [hh]
  apply h.mul_right
  exact Commute.sum_right _ _ _ fun n _ => ((Commute.refl M).pow_right n).smul_right _

private theorem geometric_unit (hu : IsNilpotent (T-1)) {m : ℕ} (hm : 0 < m) :
    IsUnit (∑ i ∈ range m, T^i) := by
  let G := fun n => ∑ i ∈ range n, T^i
  let S := ∑ i ∈ range m, G i
  have hc (n) : Commute (T-1) (G n) := (mul_geom_sum ..).trans (geom_sum_mul ..).symm
  have hS : Commute (T-1) S := Commute.sum_right _ _ _ fun i _ => hc i
  have hn : IsNilpotent ((T-1)*S) := by
    obtain ⟨n, hn⟩ := hu
    exact ⟨n, by rw [hS.mul_pow, hn, zero_mul]⟩
  have ht : IsUnit ((m:ℂ) • (1 : Mat r)) := by
    rw [isUnit_iff_isUnit_det, det_smul, det_one, mul_one]
    exact isUnit_iff_ne_zero.mpr (pow_ne_zero _ (Nat.cast_ne_zero.mpr hm.ne'))
  have he : (T-1)*S = (∑ i ∈ range m, T^i) - (m:ℂ) • (1 : Mat r) := by
    unfold S
    rw [mul_sum]
    simp only [G, mul_geom_sum, sum_sub_distrib, sum_const, card_range, Nat.cast_smul_eq_nsmul]
  have hd := hn.isUnit_add_left_of_commute ht ((Commute.one_right _).smul_right (m:ℂ))
  rwa [he, add_sub_cancel] at hd

theorem Bounds.of_power {m : ℕ} (h : Bounds a (T^m-1)) (hm : 0 < m)
    (hu : IsNilpotent (T-1)) : Bounds a (T-1) := by
  let G := ∑ i ∈ range m, T^i
  have hg : IsUnit G := geometric_unit hu hm
  have hc : Commute (T-1) G := (mul_geom_sum ..).trans (geom_sum_mul ..).symm
  intro n p
  have hn := h n p
  rw [← mul_geom_sum T m, hc.mul_pow,
    rank_mul_eq_left_of_isUnit_det _ _ ((isUnit_iff_isUnit_det _).mp (hg.pow n))] at hn
  exact hn

theorem Bounds.reverse (h : Bounds a (S-1)) (hST : S*T = 1) (hTS : T*S = 1) :
    Bounds a (T-1) := by
  have he : T-1 = -(S-1)*T := by rw [neg_sub, sub_mul, hST, one_mul]
  rw [he]
  exact h.neg.mul_right ((show Commute S T from hST.trans hTS.symm).sub_left (Commute.one_left T)).neg_left

end
end ZilberPink.Coordinates.Width

/-!
## Hodge-width monodromy theorem on a punctured disk

Take a holomorphic map from a punctured disk to the base and mark
an inner circle by any path. The bounds for its transport hold
at every positive unipotent power, even if the disk was unwound
initially at a different exponent.
-/

namespace ZilberPink.Coordinates

open Matrix WeightEstimate Energy.Hermitian
noncomputable section

namespace Width
variable {r : ℕ} {a : Fin r → ℤ} {T : Mat r}

theorem Bounds.power (h : Bounds a (T-1)) (n : ℕ) : Bounds a (T^n-1) := by
  rw [← mul_geom_sum]
  exact h.mul_right ((mul_geom_sum T n).trans (geom_sum_mul T n).symm)

theorem Bounds.unipotent_power {m : ℕ} (h : Bounds a (T^m-1)) (hm : 0 < m)
    (k : ℕ) (hk : IsNilpotent (T^k-1)) : Bounds a (T^k-1) := by
  have he := h.power k
  rw [← pow_mul, Nat.mul_comm m k, pow_mul] at he
  exact he.of_power hm hk

end Width

namespace Variation
variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M d} {p : ℂ} {r R : ℝ} {f : ℂ → X} {x : X} {T : RationalChange d}
    {D : V.LogDisk p r f x T} {H : ℂ → Mat d}

theorem LogDisk.Lift.exists_lowering (h : D.Lift H) :
    ∃ S L : Mat d, S.det ≠ 0 ∧ D.N*S = S*L ∧ ∀ i j, V.label i + 1 ≠ V.label j → L i j = 0 := by
  obtain ⟨E⟩ := exists_chains D.rational D.nilp
  have he := h.shift.limitFiltration E D.nilp D.rational D.analytic D.det h.branches
  obtain ⟨Q, B, hB, _⟩ := he.split
  exact hB.exists_lowering E

end Variation
end
end ZilberPink.Coordinates

/-!
## Hodge-width bounds for ordinary peripheral returns

The marking is arbitrary. For the exterior end use the negative
reciprocal coordinate, which reverses the orientation while
preserving the initial ray.
-/

namespace ZilberPink.Coordinates.Variation

open Matrix Energy.Hermitian AffineLine PlaneVariation PathCover RiemannCover.Inertia
noncomputable section

variable {r : ℕ}
variable {P : Finset ℂ} (V : Variation (model P) r) {x : punctured P}
    {b : Option ℂ} {g : FundamentalGroup (punctured P) x}

private theorem classical_line (y : punctured P) : classicalLine P y = (model P).point (line P y.val) :=
  congrArg (model P).point (coord_injective (coord_line y.property).symm)

private theorem around_reverse (v t : ℝ) : -(around 0 v⁻¹ t)⁻¹ = around 0 v (1-t) := by
  have he : (((2*Real.pi*(1-t):ℝ):ℂ) * Complex.I) =
      2 * (Real.pi:ℂ) * Complex.I - ((2*Real.pi*t:ℝ):ℂ) * Complex.I := by push_cast; ring
  simp only [around, zero_add, he, Complex.exp_sub, Complex.exp_two_pi_mul_I, one_div,
    Complex.ofReal_inv, _root_.mul_inv_rev, inv_inv, Complex.inv_I]
  ring

end
end ZilberPink.Coordinates.Variation

/-!
## Runs of occupied labels

A matrix lowering the label by exactly one cannot cross a gap.
Each run can be translated independently before applying the
power and rank bounds. Aligning the starts of all runs bounds
the nilpotence exponent by the length of the longest run.
-/

namespace ZilberPink.Coordinates.Width

noncomputable section

variable {r n : ℕ} {a b : Fin r → ℤ}

/-- Every interval of `n+1` consecutive integers has a missing label. -/
def NoRun (a : Fin r → ℤ) (n : ℕ) : Prop :=
  ∀ p : ℤ, ∃ t : ℕ, t ≤ n ∧ p + t ∉ Set.range a

theorem NoRun.mono (h : NoRun a n) {m : ℕ} (hm : n ≤ m) : NoRun a m := by
  intro p
  obtain ⟨t, ht, he⟩ := h p
  exact ⟨t, ht.trans hm, he⟩

theorem noRun_two (h : ∀ i j k, a i + 1 = a j → a j + 1 ≠ a k) : NoRun a 2 := by
  intro p
  by_contra! he
  obtain ⟨i, hi⟩ := he 0 (by decide)
  obtain ⟨j, hj⟩ := he 1 (by decide)
  obtain ⟨k, hk⟩ := he 2 (by decide)
  exact h i j k (by omega) (by omega)

theorem noRun_rank (a : Fin r → ℤ) : NoRun a r := by
  intro p
  by_contra! he
  have ht : ∀ i : Fin (r+1), ∃ j, a j = p + i.val :=
    fun i => he i.val (by omega)
  choose f hf using ht
  have hi : Function.Injective f := by
    intro i j hij
    have h := congrArg a hij
    rw [hf, hf] at h
    exact Fin.ext (by omega)
  have hc := Fintype.card_le_of_injective f hi
  simp only [Fintype.card_fin] at hc
  omega

/-- The length of the longest run of consecutive occupied labels. -/
def longestRun (a : Fin r → ℤ) : ℕ :=
  sInf {n | NoRun a n}

theorem noRun_longest (a : Fin r → ℤ) : NoRun a (longestRun a) :=
  Nat.sInf_mem (show {n | NoRun a n}.Nonempty from ⟨r, noRun_rank a⟩)

theorem longestRun_le_iff : longestRun a ≤ n ↔ NoRun a n :=
  ⟨(noRun_longest a).mono, fun h => Nat.sInf_le h⟩

/-- A change of labels preserving all possible lowering steps. -/
def PreservesSteps (a b : Fin r → ℤ) : Prop :=
  ∀ i j, a i + 1 = a j → b i + 1 = b j

theorem NoRun.relabel (h : NoRun a n) :
    ∃ b, PreservesSteps a b ∧ ∀ i, 1 ≤ b i ∧ b i < 1+n := by
  classical
  have he : ∀ i, ∃ t : ℕ, t ≤ n ∧ a i - t ∉ Set.range a := by
    intro i
    obtain ⟨t, ht, ha⟩ := h (a i - n)
    exact ⟨n-t, by omega, by rwa [show a i - (↑(n-t):ℤ) = a i - n + t by omega]⟩
  have hg : ∀ i, ∃ t : ℕ, a i - t ∉ Set.range a := by
    intro i
    obtain ⟨t, _, ht⟩ := he i
    exact ⟨t, ht⟩
  let d := fun i => Nat.find (hg i)
  have hgap (i) : a i - d i ∉ Set.range a := Nat.find_spec (hg i)
  have hmin (i) (t : ℕ) (ht : a i - t ∉ Set.range a) : d i ≤ t := Nat.find_min' (hg i) ht
  have hpos (i) : 0 < d i := by
    by_contra! ht
    exact hgap i ⟨i, by omega⟩
  refine ⟨fun i => d i, ?_, ?_⟩
  · intro i j hij
    have hp := hpos j
    have hu := hmin j (d i + 1) (by rw [show a j - (↑(d i + 1):ℤ) = a i - d i by omega]; exact hgap i)
    have hl := hmin i (d j - 1) (by rw [show a i - (↑(d j - 1):ℤ) = a j - d j by omega]; exact hgap j)
    change (d i:ℤ) + 1 = d j
    omega
  · intro i
    obtain ⟨t, ht, ha⟩ := he i
    have hp := hpos i
    have hu := hmin i t ha
    change 1 ≤ (d i:ℤ) ∧ (d i:ℤ) < 1+n
    omega

theorem PreservesSteps.bounds {L : Mat r} (hb : PreservesSteps a b)
    (h : ∀ i j, a i + 1 ≠ a j → L i j = 0) : Bounds b L :=
  bounds_of_lowering (fun i j hij => h i j (mt (hb i j) hij))

theorem NoRun.pow_eq_zero {L : Mat r} (ha : NoRun a n)
    (h : ∀ i j, a i + 1 ≠ a j → L i j = 0) : L^n = 0 := by
  obtain ⟨b, hb, hc⟩ := ha.relabel
  exact (hb.bounds h).pow_eq_zero hc

end
end ZilberPink.Coordinates.Width

/-!
## The monodromy theorem with gaps in the Hodge labels

The rank bounds hold simultaneously after every change of labels
that preserves one-step lowering. In particular the length of the
longest run of occupied labels bounds the nilpotence exponent,
at every unipotent power, both on disks and on marked meridians.
-/

namespace ZilberPink.Coordinates

open Matrix Energy.Hermitian AffineLine PlaneVariation PathCover RiemannCover.Inertia
noncomputable section

namespace Width
variable {r n : ℕ} {a : Fin r → ℤ} {T : Mat r}

/-- The interval bounds after any relabeling that respects successive labels. -/
def RunBounds (a : Fin r → ℤ) (M : Mat r) : Prop :=
  ∀ b, PreservesSteps a b → Bounds b M

theorem RunBounds.bounds (h : RunBounds a T) : Bounds a T :=
  h a (fun _ _ he => he)

theorem RunBounds.pow_eq_zero (h : RunBounds a T) (ha : NoRun a n) : T^n = 0 := by
  obtain ⟨b, hb, hc⟩ := ha.relabel
  exact (h _ hb).pow_eq_zero hc

theorem RunBounds.longest (h : RunBounds a T) : T^(longestRun a) = 0 :=
  h.pow_eq_zero (noRun_longest a)

theorem RunBounds.unipotent_power {m : ℕ} (h : RunBounds a (T^m-1)) (hm : 0 < m)
    (k : ℕ) (hk : IsNilpotent (T^k-1)) : RunBounds a (T^k-1) :=
  fun _ hb => (h _ hb).unipotent_power hm k hk

end Width

namespace Variation
variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {R u : ℝ} {p : ℂ} {f : ℂ → X}

section Disk
variable {V : Variation M r} {x : X} {T : RationalChange r}
    {D : V.LogDisk p u f x T} {H : ℂ → Mat r}

theorem LogDisk.Lift.run_bounds (h : D.Lift H) :
    Width.RunBounds V.label D.N ∧ Width.RunBounds V.label (T.l^D.m - 1) := by
  obtain ⟨S, L, hs, he, hL⟩ := h.exists_lowering
  have hn : Width.RunBounds V.label D.N := fun _ hb => (hb.bounds hL).similar hs he
  refine ⟨hn, ?_⟩
  rw [← D.peripheral]
  exact fun _ hb => (hn _ hb).neg.exp_sub_one D.nilp.neg

variable (V) (hf : ∀ t ∈ finiteEnd p R, M.HolomorphicCurveAt f t)
    (hu : 0 < u) (hR : u < R) (γ : Path (M.point (f (around p u 0))) (M.point x))

theorem holomorphicDisk_runs :
    ∃ m : ℕ, 0 < m ∧ Width.RunBounds V.label
      ((V.transportChange ((γ.symm.trans (ProjectiveModel.holomorphicTurn hf hu hR)).trans γ)).l^m - 1) := by
  obtain ⟨D, _, H, h⟩ := V.holomorphicDisk_gradedLift hf hu hR γ
  exact ⟨D.m, D.pos, h.run_bounds.2⟩

theorem holomorphicDisk_gaps {d : ℕ} (hd : Width.NoRun V.label d) :
    ∃ m : ℕ, 0 < m ∧
      ((V.transportChange ((γ.symm.trans (ProjectiveModel.holomorphicTurn hf hu hR)).trans γ)).l^m - 1)^d = 0 := by
  obtain ⟨m, hm, h⟩ := V.holomorphicDisk_runs hf hu hR γ
  exact ⟨m, hm, h.pow_eq_zero hd⟩

theorem holomorphicDisk_unipotent_gaps (k : ℕ)
    (hk : IsNilpotent
      ((V.transportChange ((γ.symm.trans (ProjectiveModel.holomorphicTurn hf hu hR)).trans γ)).l^k - 1))
    {d : ℕ} (hd : Width.NoRun V.label d) :
    ((V.transportChange ((γ.symm.trans (ProjectiveModel.holomorphicTurn hf hu hR)).trans γ)).l^k - 1)^d = 0 := by
  obtain ⟨m, hm, h⟩ := V.holomorphicDisk_runs hf hu hR γ
  exact (h.unipotent_power hm k hk).pow_eq_zero hd

end Disk

theorem holomorphicDisk_based_runs (V : Variation M r) (hf : ∀ t ∈ finiteEnd p R, M.HolomorphicCurveAt f t)
    (hu : 0 < u) (hR : u < R) {x y : M.Points} (η : Path x y) (γ : Path y y)
    (he : ∀ t, γ t = M.point (f (around p u t.val))) :
    ∃ m : ℕ, 0 < m ∧ Width.RunBounds V.label ((V.transportChange ((η.trans γ).trans η.symm)).l ^ m - 1) := by
  have hy : y = M.point (f (around p u 0)) := γ.source.symm.trans (he 0)
  subst y
  have hγ : γ = ProjectiveModel.holomorphicTurn hf hu hR := Path.ext (funext he)
  rw [hγ]
  nth_rw 1 [← Path.symm_symm η]
  exact V.holomorphicDisk_runs (x := M.value x) hf hu hR η.symm

private theorem reverse_runs (V : Variation M r) {x y : M.Points} (η : Path x y) (γ : Path y y) {m : ℕ}
    (h : Width.RunBounds V.label ((V.transportChange ((η.trans γ.symm).trans η.symm)).l ^ m - 1)) :
    Width.RunBounds V.label ((V.transportChange ((η.trans γ).trans η.symm)).l ^ m - 1) := by
  let A := V.transportChange ((η.trans γ).trans η.symm)
  have he : V.transportChange ((η.trans γ.symm).trans η.symm) = A⁻¹ := by
    simp [A, transportChange_trans_mul, transportChange_symm, _root_.mul_inv_rev, mul_assoc]
  rw [he] at h
  change Width.RunBounds V.label (A.v ^ m - 1) at h
  have hc : Commute A.v A.l := A.vl.trans A.lv.symm
  exact fun _ hb => (h _ hb).reverse (by rw [←hc.mul_pow, A.vl, one_pow]) (by rw [←hc.symm.mul_pow, A.lv, one_pow])

variable {P : Finset ℂ} (V : Variation (model P) r) {x : punctured P}
    {b : Option ℂ} {g : FundamentalGroup (punctured P) x}



theorem meridian_runs (hg : Meridian b g) :
    ∃ m : ℕ, 0 < m ∧ Width.RunBounds V.label ((V.loopMatrices (classicalLine P) x g)^m-1) := by
  cases b with
  | some p =>
    obtain ⟨R, u, hu, hR, hU, hg⟩ := hg
    obtain ⟨y, η, γ, he, hγ⟩ := peripheralLoop_iff.mp hg
    change g = FundamentalGroup.fromPath (.mk ((η.trans γ).trans η.symm)) at hγ
    rw [hγ, loopMatrices_path, Path.map_trans, Path.map_trans, ←Path.map_symm]
    apply V.holomorphicDisk_based_runs (fun t ht => line_curve P t (hU ht)) hu hR
    intro t
    change classicalLine P (γ t) = _
    rw [classical_line, he t]
  | none =>
    obtain ⟨R, u, hR, hu, hU, hg⟩ := hg
    obtain ⟨y, η, γ, he, hγ⟩ := peripheralLoop_iff.mp hg
    change g = FundamentalGroup.fromPath (.mk ((η.trans γ).trans η.symm)) at hγ
    rw [hγ, loopMatrices_path, Path.map_trans, Path.map_trans, ←Path.map_symm]
    let f := fun z : ℂ => line P (-z⁻¹)
    have hf : ∀ z ∈ finiteEnd 0 R⁻¹, (model P).HolomorphicCurveAt f z := by
      intro z hz
      have hz' : 0 < ‖z‖ ∧ ‖z‖ < R⁻¹ := by simpa [finiteEnd] using hz
      have ht : -z⁻¹ ∈ infinityEnd R := by
        change R < ‖-z⁻¹‖
        rw [norm_neg, norm_inv]
        exact (lt_inv_comm₀ hR hz'.1).mpr hz'.2
      exact (line_curve P _ (hU ht)).comp (g := fun w : ℂ => -w⁻¹)
        (analyticAt_id.inv (norm_pos_iff.mp hz'.1)).neg
    let α := η.map (classicalLine P).continuous
    let β := γ.map (classicalLine P).continuous
    have hc : ∀ t, β.symm t = (model P).point (f (around 0 u⁻¹ t.val)) := by
      intro t
      change classicalLine P (γ (unitInterval.symm t)) = _
      rw [classical_line, he, show (unitInterval.symm t).val = 1-t.val from rfl, ←around_reverse]
    obtain ⟨m, hm, hb⟩ := V.holomorphicDisk_based_runs hf (inv_pos.mpr (hR.trans hu))
      (inv_lt_inv₀ (hR.trans hu) hR |>.mpr hu) α β.symm hc
    exact ⟨m, hm, reverse_runs V α β hb⟩

theorem meridian_unipotent_runs (hg : Meridian b g) (k : ℕ)
    (hu : IsNilpotent ((V.loopMatrices (classicalLine P) x g)^k-1)) :
    Width.RunBounds V.label ((V.loopMatrices (classicalLine P) x g)^k-1) := by
  obtain ⟨m, hm, h⟩ := V.meridian_runs hg
  exact h.unipotent_power hm k hu

theorem rank_meridian (hg : Meridian b g) (hT : IsNilpotent (V.loopMatrices (classicalLine P) x g - 1)) (p : ℤ) :
    (V.loopMatrices (classicalLine P) x g - 1).rank + (Finset.univ.filter fun i => V.label i = p).card ≤ r := by
  obtain ⟨m, hm, h⟩ := V.meridian_runs hg
  exact (h.bounds.of_power hm hT).rank p

theorem meridian_gaps (hg : Meridian b g) {d : ℕ} (hd : Width.NoRun V.label d) :
    ∃ m : ℕ, 0 < m ∧ ((V.loopMatrices (classicalLine P) x g)^m-1)^d = 0 := by
  obtain ⟨m, hm, h⟩ := V.meridian_runs hg
  exact ⟨m, hm, h.pow_eq_zero hd⟩

theorem meridian_unipotent_gaps (hg : Meridian b g) (k : ℕ)
    (hu : IsNilpotent ((V.loopMatrices (classicalLine P) x g)^k-1))
    {d : ℕ} (hd : Width.NoRun V.label d) :
    ((V.loopMatrices (classicalLine P) x g)^k-1)^d = 0 :=
  (V.meridian_unipotent_runs hg k hu).pow_eq_zero hd

end Variation
end
end ZilberPink.Coordinates
