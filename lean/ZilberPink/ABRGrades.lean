import ZilberPink.ABRFlag

/-!
# Counting the indices of the induced filtration

Each index occurs with multiplicity the dimension drop
at that step. Telescoping counts exactly the dimension
of the space of polynomial functions.
-/

namespace ZilberPink.Coordinates.Jets

open Module
noncomputable section

variable {r : ℕ} (G : Set (Mat r)) (a : Fin r → ℤ) (B : Mat r) (d : ℕ)

def gradeDim (j : ℕ) := finrank ℂ (dormant G a B d ((j:ℤ) - radius a*d))

abbrev Grade :=
  Σ j : Fin (2*(radius a*d)+1), Fin (gradeDim G a B d j - gradeDim G a B d (j.val+1))

private theorem graded_sum (D : ℕ → ℕ) (hd : Antitone D) (m : ℕ) :
    (∑ i : Fin m, (D i - D (i.val+1))) + D m = D 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,add_assoc,Nat.sub_add_cancel (hd (Nat.le_add_right m 1)),ih]

theorem card_grade (hB : B.det ≠ 0) :
    Fintype.card (Grade G a B d) = finrank ℂ (groupPolynomials G d) := by
  let D := gradeDim G a B d
  have h : Antitone D := fun i j hij => Submodule.finrank_mono
    (dormant_antitone G a B d (sub_le_sub_right (Nat.cast_le.mpr hij) _))
  let m := 2*(radius a*d)+1
  have hm : D m = 0 := by
    unfold D gradeDim
    rw [dormant_high G a B (by dsimp only [m]; push_cast; omega),finrank_bot]
  have h₀ : D 0 = finrank ℂ (groupPolynomials G d) := by
    unfold D gradeDim
    rw [dormant_low G a B hB (by simp),finrank_top]
  have ht := graded_sum D h m
  rw [hm,add_zero,h₀] at ht
  rw [Fintype.card_sigma]
  simpa only [Fintype.card_fin] using ht

def gradeIndex (j : Grade G a B d) : ℝ := j.1.val - (radius a:ℝ)*d

theorem gradeIndex_bound (j : Grade G a B d) :
    |gradeIndex G a B d j| ≤ (radius a:ℝ)*d := by
  have h : j.1.val ≤ 2*(radius a*d) := Nat.lt_succ_iff.mp j.1.isLt
  have h' : (j.1.val:ℝ) ≤ 2*((radius a:ℝ)*d) := by exact_mod_cast h
  unfold gradeIndex
  rw [abs_le]
  constructor <;> linarith only [h',Nat.cast_nonneg (α := ℝ) j.1.val]

def dormantWeight := ∑ j : Grade G a B d, gradeIndex G a B d j

theorem exists_dormantIndices (hB : B.det ≠ 0) :
    ∃ H : Fin (finrank ℂ (groupPolynomials G d)) → ℝ,
      (∀ i, |H i| ≤ (radius a:ℝ)*d) ∧ ∑ i, H i = dormantWeight G a B d := by
  let e := (Fintype.equivFinOfCardEq (card_grade G a B d hB)).symm
  exact ⟨fun i => gradeIndex G a B d (e i),fun i => gradeIndex_bound G a B d (e i),
    e.sum_comp (gradeIndex G a B d)⟩

end
end ZilberPink.Coordinates.Jets
