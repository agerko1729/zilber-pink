import ZilberPink.Scalar
import ZilberPink.Filtered
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Ring

/-!
# The actual image ranks in the scalar test (Lemma 5.4)

A filtration step in the image of the convolution is spanned by finitely
many columns polynomial in the scalar parameter. The determinant tests
below measure the dimension of the column space. They allow independent
numbers of columns and rows in the different steps. The adelic comparison
of the two specializations remains an external hypothesis.
-/

namespace ZilberPink.FlagRank

open Matrix

variable {K : Type*} [Field K] {m n k : ℕ}

theorem independent_rows (A : Matrix (Fin m) (Fin n) K) (h : k ≤ A.rank) :
    ∃ r : Fin k → Fin m, LinearIndependent K (A.submatrix r id).row := by
  rw [A.rank_eq_finrank_span_row] at h
  obtain ⟨b, hb, _, hind⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range A.row)
  choose r hr using fun j => hb (Fin.castLE h j)
  have he : (A.submatrix r id).row = b ∘ Fin.castLE h := funext hr
  exact ⟨r, he.symm ▸ hind.comp _ (Fin.castLE_injective h)⟩

/-- Independent columns and then independent rows of the selected
column matrix give an ordinary minor of any requested size. -/
theorem rank_iff_minor (A : Matrix (Fin m) (Fin n) K) (k : ℕ) :
    k ≤ A.rank ↔ ∃ (r : Fin k → Fin m) (c : Fin k → Fin n),
      (A.submatrix r c).det ≠ 0 := by
  constructor
  · intro h
    obtain ⟨c, hc⟩ := independent_rows A.transpose (k := k) (by rwa [rank_transpose])
    let B := A.submatrix id c
    have ht : LinearIndependent K B.transpose.row := hc
    have hr : k ≤ B.rank := by
      rw [← rank_transpose B, ht.rank_matrix, Fintype.card_fin]
    obtain ⟨r, hr⟩ := independent_rows B hr
    have hs : LinearIndependent K (A.submatrix r c).row := hr
    have hu := linearIndependent_rows_iff_isUnit.mp hs
    exact ⟨r, c, ((isUnit_iff_isUnit_det _).mp hu).ne_zero⟩
  · rintro ⟨r, c, hd⟩
    have hr : (A.submatrix r c).rank = Fintype.card (Fin k) :=
      (linearIndependent_rows_of_det_ne_zero hd).rank_matrix
    have hs := rank_submatrix_le A r c
    rwa [hr, Fintype.card_fin] at hs

abbrev PolyMatrix (m n : ℕ) := Matrix (Fin m) (Fin n) (Polynomial ℂ)

noncomputable def specialize (A : PolyMatrix m n) (y : ℂ) : Matrix (Fin m) (Fin n) ℂ :=
  A.map (Polynomial.evalRingHom y)

/-- The list of all ordered minors. Repeated rows or columns cause no
difficulty since their determinants vanish. -/
noncomputable def minors (A : PolyMatrix m n) (k : ℕ) : Finset (Polynomial ℂ) := by
  classical
  exact Finset.univ.image (fun rc : (Fin k → Fin m) × (Fin k → Fin n) =>
    (A.submatrix rc.1 rc.2).det)

theorem eval_minor (A : PolyMatrix m n) (y : ℂ) (r : Fin k → Fin m) (c : Fin k → Fin n) :
    (A.submatrix r c).det.eval y = ((specialize A y).submatrix r c).det :=
  (Polynomial.evalRingHom y).map_det (A.submatrix r c)

theorem rank_iff_eval_minor (A : PolyMatrix m n) (y : ℂ) (k : ℕ) :
    k ≤ (specialize A y).rank ↔ ∃ p ∈ minors A k, p.eval y ≠ 0 := by
  classical
  rw [rank_iff_minor]
  constructor
  · rintro ⟨r, c, h⟩
    exact ⟨(A.submatrix r c).det, Finset.mem_image.mpr ⟨(r, c), Finset.mem_univ _, rfl⟩,
      by rwa [eval_minor]⟩
  · rintro ⟨p, hp, h⟩
    obtain ⟨⟨r, c⟩, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨r, c, by rwa [← eval_minor]⟩


variable {I : Type*} [Fintype I] {a b : I → ℕ} (A : ∀ i, PolyMatrix (a i) (b i))

/-- The positive rank thresholds of all steps together. -/
noncomputable def tests (t : Σ i, Fin (b i)) : Finset (Polynomial ℂ) :=
  minors (A t.1) (t.2.val + 1)

theorem active_iff (y : ℂ) (i : I) (j : Fin (b i)) :
    (⟨i, j⟩ : Σ i, Fin (b i)) ∈ Scalar.active (tests A) y ↔
      j.val < (specialize (A i) y).rank := by
  rw [Scalar.mem_active]
  exact (rank_iff_eval_minor (A i) y (j.val + 1)).symm

/-- The threshold count in `Scalar.weight` is exactly a sum of image
dimensions, including steps of dimension zero. -/
theorem card_active (y : ℂ) :
    (Scalar.active (tests A) y).card = ∑ i, (specialize (A i) y).rank := by
  classical
  let bound := fun i => (specialize (A i) y).rank_le_width
  have he : Scalar.active (tests A) y =
      Finset.univ.sigma (fun i => Finset.univ.map (Fin.castLEEmb (bound i))) := by
    ext ⟨i, j⟩
    simp only [active_iff, Finset.mem_sigma, Finset.mem_univ, Finset.mem_map, true_and]
    constructor
    · intro h
      exact ⟨⟨j.val, h⟩, Fin.ext rfl⟩
    · rintro ⟨k, hk⟩
      have he : k.val = j.val := congrArg (fun t : Fin (b i) => t.val) hk
      exact he ▸ k.isLt
  rw [he, Finset.card_sigma]
  simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin]

/-- One reflection simultaneously realizes the maximum rank of
every matrix, avoiding the distinguished scalar itself. -/
theorem exists_regular_reflection (z : ℂ) :
    ∃ n : ℕ, (n : ℂ) - z ≠ z ∧ ∀ i y,
      (specialize (A i) y).rank ≤ (specialize (A i) ((n : ℂ) - z)).rank := by
  obtain ⟨n, hn, he⟩ := Scalar.exists_regular_reflection (tests A) z
  refine ⟨n, hn, fun i y => ?_⟩
  by_contra! h
  let j : Fin (b i) := ⟨_, h.trans_le (specialize (A i) y).rank_le_width⟩
  have hj := he y ((active_iff A y i j).mpr h)
  exact (lt_irrefl _) ((active_iff A _ i j).mp hj)

/-- The image of the highest input line under the surjection of
Lemma 5.4, written as a one-column matrix. -/
def topColumn (z y : ℂ) (v : Fin m → ℂ) : Matrix (Fin m) (Fin 1) ℂ :=
  fun i _ => (z - y) * v i

theorem rank_topColumn (z y : ℂ) (v : Fin m → ℂ) (hv : v ≠ 0) :
    (topColumn z y v).rank = if y = z then 0 else 1 := by
  by_cases h : y = z
  · have he : topColumn z y v = 0 := by ext; simp [topColumn, h]
    rw [he, rank_zero, if_pos h]
  · have hn : (z - y) • v ≠ 0 := by
      rw [sub_smul]
      exact mt (Scalar.top_vanishes_iff z y v hv).mp h
    have he : Set.range (topColumn z y v).col = {(z - y) • v} := by
      change Set.range (fun _ : Fin 1 => (z - y) • v) = _
      exact Set.range_const
    rw [if_neg h, rank_eq_finrank_span_cols, he, finrank_span_singleton hn]

/-- A common bottom contribution followed by the ranks of the
intermediate image steps and of the top step. -/
noncomputable def weight (c : ℤ) (z y : ℂ) (v : Fin m → ℂ) : ℤ :=
  c + (∑ i, (specialize (A i) y).rank : ℕ) + (topColumn z y v).rank

theorem weight_eq_scalar (c : ℤ) (z y : ℂ) (v : Fin m → ℂ) (hv : v ≠ 0) :
    weight A c z y v = Scalar.weight c (tests A) z y := by
  rw [weight, Scalar.weight, card_active, rank_topColumn z y v hv]
  split <;> rfl

theorem weight_jump (c : ℤ) (z : ℂ) (v : Fin m → ℂ) (hv : v ≠ 0) :
    ∃ n : ℕ, weight A c z z v < weight A c z ((n : ℂ) - z) v := by
  obtain ⟨n, hn⟩ := Scalar.weight_jump c (tests A) z
  exact ⟨n, by rwa [weight_eq_scalar _ _ _ _ _ hv, weight_eq_scalar _ _ _ _ _ hv]⟩


/-- Summation by parts, with the terminal term explicit. -/
theorem graded_sum (l : ℤ) (d : ℕ → ℤ) (s : ℕ) :
    ∑ j ∈ Finset.range (s + 1), (l + j) * (d j - d (j + 1)) =
      l * d 0 + (∑ j ∈ Finset.range s, d (j + 1)) - (l + s) * d (s + 1) := by
  induction s with
  | zero => simp [mul_sub]
  | succ s ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    ring

section Flag

/-- The filtration is indexed starting at an arbitrary integer `l`.
Position zero stores the step at `l`, position one the step at `l+1`. -/
abbrev Steps (m : ℕ) := ℕ → Submodule ℂ (Fin m → ℂ)

/-- The sum of the indices times the dimensions of the actual graded
quotients, through the step of index `l+s` inclusive. -/
noncomputable def gradedWeight (l : ℤ) (s : ℕ) (H : Steps m) : ℤ :=
  ∑ j ∈ Finset.range (s + 1),
    (l + j) * (Module.finrank ℂ (↥(H j) ⧸ (H (j + 1)).comap (H j).subtype) : ℤ)

theorem gradedWeight_eq_sum (l : ℤ) (s : ℕ) (H : Steps m)
    (hdesc : Antitone H) (hbot : H 0 = ⊤) (hend : H (s + 1) = ⊥) :
    gradedWeight l s H = l * m + ∑ j ∈ Finset.range s, (Module.finrank ℂ (H (j + 1)) : ℤ) := by
  let d := fun j => (Module.finrank ℂ (H j) : ℤ)
  have he : gradedWeight l s H =
      ∑ j ∈ Finset.range (s + 1), (l + j) * (d j - d (j + 1)) := by
    apply Finset.sum_congr rfl
    intro j _
    rw [← Filtered.rank_eq_quotient, Filtered.rank, inf_eq_right.mpr (hdesc (Nat.le_succ j))]
  have hz : d 0 = m := by
    dsimp only [d]
    rw [hbot, finrank_top, Module.finrank_pi, Fintype.card_fin]
  have hs : d (s + 1) = 0 := by
    dsimp only [d]
    rw [hend, finrank_bot, Nat.cast_zero]
  rw [he, graded_sum, hz, hs, mul_zero, sub_zero]

variable {s : ℕ} {w : Fin s → ℕ} (P : ∀ i, PolyMatrix m (w i))

/-- This is the finite linear-algebra description needed of the image
flag. Each intermediate subspace is a column space. The last step
is the image of the distinguished top line. -/
structure Presents (H : Steps m) (z y : ℂ) (v : Fin m → ℂ) : Prop where
  desc : Antitone H
  lower : H 0 = ⊤
  upper : H (s + 2) = ⊥
  middle : ∀ i : Fin s, H (i.val + 1) = (specialize (P i) y).mulVecLin.range
  last : H (s + 1) = (topColumn z y v).mulVecLin.range

theorem gradedWeight_eq_weight (l : ℤ) {H : Steps m} {z y : ℂ} {v : Fin m → ℂ}
    (h : Presents P H z y v) :
    gradedWeight l (s + 1) H = weight P (l * m) z y v := by
  have hmid : (∑ j ∈ Finset.range s, (Module.finrank ℂ (H (j + 1)) : ℤ)) =
      (∑ i, (specialize (P i) y).rank : ℕ) := by
    rw [Nat.cast_sum, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    rw [h.middle j]
    rfl
  rw [gradedWeight_eq_sum l (s + 1) H h.desc h.lower h.upper, Finset.sum_range_succ, hmid,
    h.last, weight, add_assoc]
  rfl

/-- Strict jump of the ordinary integer weight of the image flag. -/
theorem gradedWeight_jump (l : ℤ) (H : ℂ → Steps m) (z : ℂ) (v : Fin m → ℂ) (hv : v ≠ 0)
    (h : ∀ y, Presents P (H y) z y v) :
    ∃ n : ℕ, gradedWeight l (s + 1) (H z) < gradedWeight l (s + 1) (H ((n : ℂ) - z)) := by
  obtain ⟨n, hn⟩ := weight_jump P (l * m) z v hv
  exact ⟨n, by rwa [gradedWeight_eq_weight P l (h z), gradedWeight_eq_weight P l (h _)]⟩

/-- The exact comparison of the two graded weights is still required
to deduce algebraicity of the scalar. -/
theorem algebraic_of_gradedWeight_comparison (l : ℤ) (H : ℂ → Steps m)
    (z : ℂ) (v : Fin m → ℂ) (hv : v ≠ 0) (h : ∀ y, Presents P (H y) z y v)
    (compare : ¬ IsAlgebraic ℚ z → ∀ n : ℕ,
      gradedWeight l (s + 1) (H z) = gradedWeight l (s + 1) (H ((n : ℂ) - z))) :
    IsAlgebraic ℚ z := by
  by_contra hn
  obtain ⟨n, he⟩ := gradedWeight_jump P l H z v hv h
  exact he.ne (compare hn n)

end Flag


section Convolution

abbrev Space (m : ℕ) := Fin m → ℂ

/-- Applying a linear pencil to a basis of its source gives a
polynomial matrix with the same image in every specialization. -/
theorem pencil_matrix {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (f g : V →ₗ[ℂ] Space m) :
    ∃ P : PolyMatrix m (Module.finrank ℂ V), ∀ y : ℂ,
      (f - y • g).range = (specialize P y).mulVecLin.range := by
  let b := Module.finBasis ℂ V
  let P : PolyMatrix m (Module.finrank ℂ V) := fun i j =>
    Polynomial.C (f (b j) i) - Polynomial.X * Polynomial.C (g (b j) i)
  refine ⟨P, fun y => ?_⟩
  have he : (specialize P y).col = (f - y • g) ∘ b := by
    funext j i
    change (Polynomial.C (f (b j) i) - Polynomial.X * Polynomial.C (g (b j) i)).eval y =
      f (b j) i - y * g (b j) i
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [Matrix.range_mulVecLin, he, Set.range_comp, ← Submodule.map_span, b.span_eq,
    LinearMap.range_eq_map]

abbrev PairSteps (m : ℕ) := ℕ → Submodule ℂ (Space m × Space m)

noncomputable def first (m : ℕ) := LinearMap.fst ℂ (Space m) (Space m)

noncomputable def second (m : ℕ) := LinearMap.snd ℂ (Space m) (Space m)

/-- Coordinate description of the image of the convolution with
the flag that is full in degree zero and has line `(1,y)` in degree
one. On the full step, the images of `(0,-1)` and `(1,0)` give the
two projections. On the line the map is `(p,q) ↦ q - y p`.
Positions below zero are understood to be full. -/
noncomputable def imageSteps (D : PairSteps m) (y : ℂ) : Steps m := fun j =>
  (D j).map (first m) ⊔ (D j).map (second m) ⊔ (D (j - 1)).map (second m - y • first m)

theorem imageSteps_antitone {D : PairSteps m} (hd : Antitone D) (y : ℂ) :
    Antitone (imageSteps D y) := by
  intro i j h
  exact sup_le_sup (sup_le_sup (Submodule.map_mono (hd h)) (Submodule.map_mono (hd h)))
    (Submodule.map_mono (hd (Nat.sub_le_sub_right h 1)))

theorem imageSteps_matrix (D : PairSteps m) (j : ℕ) :
    ∃ (w : ℕ) (P : PolyMatrix m w), ∀ y,
      imageSteps D y j = (specialize P y).mulVecLin.range := by
  let u := ((first m).domRestrict (D j)).coprod ((second m).domRestrict (D j))
  let f := u.coprod ((second m).domRestrict (D (j - 1)))
  let g := (0 : (↥(D j) × ↥(D j)) →ₗ[ℂ] Space m).coprod
    ((first m).domRestrict (D (j - 1)))
  obtain ⟨P, hP⟩ := pencil_matrix f g
  refine ⟨_, P, fun y => ?_⟩
  have he : f - y • g = u.coprod ((second m - y • first m).domRestrict (D (j - 1))) := by
    apply LinearMap.ext
    intro x
    change (u x.1 + second m x.2.1) - y • (0 + first m x.2.1) =
      u x.1 + (second m x.2.1 - y • first m x.2.1)
    rw [zero_add, add_sub_assoc]
  rw [← hP, he, LinearMap.range_coprod]
  simp only [u, LinearMap.range_coprod, LinearMap.range_domRestrict, imageSteps]

theorem imageSteps_top {D : PairSteps m} {s : ℕ} {v : Space m} {z : ℂ}
    (htop : D s = Submodule.span ℂ {(v, z • v)}) (hend : D (s + 1) = ⊥) (y : ℂ) :
    imageSteps D y (s + 1) = (topColumn z y v).mulVecLin.range := by
  have he : Set.range (topColumn z y v).col = {(z - y) • v} := by
    change Set.range (fun _ : Fin 1 => (z - y) • v) = _
    exact Set.range_const
  rw [imageSteps, hend, Submodule.map_bot, Submodule.map_bot, bot_sup_eq, bot_sup_eq,
    Nat.add_sub_cancel, htop, Submodule.map_span, Set.image_singleton, Matrix.range_mulVecLin, he]
  change Submodule.span ℂ {z • v - y • v} = Submodule.span ℂ {(z - y) • v}
  rw [sub_smul]

/-- The linear-algebraic part of Lemma 5.4 starting with the
descending flag itself. No polynomial presentation is assumed. -/
theorem image_weight_jump (D : PairSteps m) (s : ℕ) (l : ℤ) (v : Space m) (hv : v ≠ 0)
    (z : ℂ) (hd : Antitone D) (hbot : D 0 = ⊤)
    (htop : D s = Submodule.span ℂ {(v, z • v)}) (hend : D (s + 1) = ⊥) :
    ∃ n : ℕ, gradedWeight l (s + 1) (imageSteps D z) <
      gradedWeight l (s + 1) (imageSteps D ((n : ℂ) - z)) := by
  choose w P hP using fun i : Fin s => imageSteps_matrix D (i.val + 1)
  apply gradedWeight_jump P l (imageSteps D) z v hv
  intro y
  refine ⟨imageSteps_antitone hd y, ?_, ?_, fun i => hP i y, imageSteps_top htop hend y⟩
  · rw [imageSteps, hbot, ← LinearMap.range_eq_map, first, Submodule.range_fst,
      top_sup_eq, top_sup_eq]
  · have he : D (s + 2) = ⊥ := bot_unique ((hd (by omega : s + 1 ≤ s + 2)).trans_eq hend)
    rw [imageSteps, he, show s + 2 - 1 = s + 1 by omega, hend]
    simp

/-- Algebraicity follows if the two exact image weights agree under a
transcendence assumption. Establishing that equality by adelic
measurements for generated flags is outside this module. -/
theorem algebraic_of_image_comparison (D : PairSteps m) (s : ℕ) (l : ℤ)
    (v : Space m) (hv : v ≠ 0) (z : ℂ) (hd : Antitone D) (hbot : D 0 = ⊤)
    (htop : D s = Submodule.span ℂ {(v, z • v)}) (hend : D (s + 1) = ⊥)
    (compare : ¬ IsAlgebraic ℚ z → ∀ n : ℕ,
      gradedWeight l (s + 1) (imageSteps D z) =
        gradedWeight l (s + 1) (imageSteps D ((n : ℂ) - z))) :
    IsAlgebraic ℚ z := by
  by_contra hn
  obtain ⟨n, he⟩ := image_weight_jump D s l v hv z hd hbot htop hend
  exact he.ne (compare hn n)

end Convolution

end ZilberPink.FlagRank
