import ZilberPink.FlagRank
import ZilberPink.MinorGap
import ZilberPink.PreciseDirections

/-!
# Selecting a full rank minor on an ultrafilter

For a sequence of matrices of fixed shape only finitely many
ordered square minors have size at most both dimensions. One
of them has full rank and nonzero determinant eventually. A
gap for each fixed minor bounds the reciprocal of this chosen
determinant. The correction of projected directions then
requires no prior choice of rows or columns.
-/

namespace ZilberPink

open Filter Precision

variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ}

namespace MinorCorrection

variable {I J K : Type*} [Fintype I] [Fintype J] [Field K]

/-- Full rank also allows the empty minor, with determinant one. -/
theorem exists_fullRank_minor (A : Matrix I J K) :
    ∃ (row : Fin A.rank → I) (col : Fin A.rank → J), (A.submatrix row col).det ≠ 0 := by
  let p := (Fintype.equivFin I).symm
  let q := (Fintype.equivFin J).symm
  obtain ⟨s, t, hd⟩ := (FlagRank.rank_iff_minor (A.submatrix p q) A.rank).mp
    (A.rank_submatrix p q).ge
  exact ⟨p ∘ s, q ∘ t, hd⟩

/-- A single size and two fixed ordered index lists work eventually. -/
theorem eventually_fullRank_minor (L : Ultrafilter ℕ) (A : ℕ → Matrix I J K) :
    ∃ b ≤ min (Fintype.card I) (Fintype.card J), ∃ (row : Fin b → I) (col : Fin b → J),
      ∀ᶠ n in (L : Filter ℕ), (A n).rank = b ∧ ((A n).submatrix row col).det ≠ 0 := by
  let m := min (Fintype.card I) (Fintype.card J)
  let T := Σ b : Fin (m + 1), (Fin b.val → I) × (Fin b.val → J)
  have h : ∀ᶠ n in (L : Filter ℕ), ∃ z : T,
      (A n).rank = z.1.val ∧ ((A n).submatrix z.2.1 z.2.2).det ≠ 0 := by
    refine Eventually.of_forall fun n => ?_
    have hr : (A n).rank ≤ m := le_min (A n).rank_le_card_height (A n).rank_le_card_width
    obtain ⟨s, t, hd⟩ := exists_fullRank_minor (A n)
    exact ⟨⟨⟨(A n).rank, Nat.lt_succ_of_le hr⟩, s, t⟩, rfl, hd⟩
  obtain ⟨⟨b, row, col⟩, he⟩ := Ultrafilter.eventually_exists_iff.mp h
  exact ⟨b.val, Nat.le_of_lt_succ b.isLt, row, col, he⟩

/-- The gap assumption is only needed for a finite list of fixed minors. -/
def FixedMinorGap (L : Ultrafilter ℕ) (u : ℕ → ℕ) (g : ℝ) (A : ℕ → Matrix I J ℂ) : Prop :=
  ∀ b ≤ min (Fintype.card I) (Fintype.card J), ∀ (row : Fin b → I) (col : Fin b → J),
    Negligible L u g (fun n => ((A n).submatrix row col).det) →
    ∀ᶠ n in (L : Filter ℕ), ((A n).submatrix row col).det = 0

variable {A : ℕ → Matrix I J ℂ}

theorem FixedMinorGap.exists_minor (hgap : FixedMinorGap L u g A) :
    ∃ (b : ℕ) (row : Fin b → I) (col : Fin b → J),
      (∀ᶠ n in (L : Filter ℕ), (A n).rank = b ∧ ((A n).submatrix row col).det ≠ 0) ∧
      Moderate L u g (fun n => ((A n).submatrix row col).det⁻¹) := by
  obtain ⟨b, hb, row, col, h⟩ := eventually_fullRank_minor L A
  have hn := not_negligible_of_gap (h.mono fun _ hn => hn.2) (hgap b hb row col)
  exact ⟨b, row, col, h, (inv_of_not_negligible hn).2⟩

variable {S T : Type*} [Fintype S] [Fintype T] [DecidableEq T]
  {B : ℕ → Matrix J T ℂ} {P : ℕ → Matrix S J ℂ} {Q : ℕ → Matrix T S ℂ}

/-- From a gap for the fixed minors and negligible residuals, find
exact kernel columns whose projections remain independent eventually. -/
theorem exists_exact_columns_of_gap (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hA : ∀ i j, Moderate L u g (fun n => A n i j)) (hgap : FixedMinorGap L u g A)
    (hres : ∀ i j, Negligible L u g (fun n => (A n * B n) i j))
    (hP : ∀ i j, Moderate L u g (fun n => P n i j))
    (hQ : ∀ i j, Moderate L u g (fun n => Q n i j))
    (hleft : ∀ᶠ n in (L : Filter ℕ), Q n * (P n * B n) = 1) :
    ∃ W : ℕ → Matrix J T ℂ, (∀ n, A n * W n = 0) ∧
      (∀ i j, Negligible L u g (fun n => W n i j - B n i j)) ∧
      ∀ᶠ n in (L : Filter ℕ), LinearIndependent ℂ (P n * W n).col := by
  obtain ⟨b, row, col, hfull, hdet⟩ := hgap.exists_minor
  have hm := moderate_inv hu (A := fun n => (A n).submatrix row col)
    (fun i j => hA (row i) (col j)) hdet
  exact exists_exact_columns (row := fun _ => row) (col := fun _ => col) hu hfull
    (fun i j => hres (row i) j) hm hP hQ hleft

end MinorCorrection

namespace Coordinates

variable {r s t k : ℕ}

/-- Supply the corrected directions of the comparison germ using
a gap on the fixed minors of the filtration-lowering matrix. -/
theorem eventually_directions_of_gap (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (a : Fin r → ℤ) (H : ℕ → Mat r) (Ψ : ℕ → Vec t → Mat r) (p : ℕ → Vec t → Vec s)
    (hH : ∀ᶠ n in (L : Filter ℕ), (H n).det ≠ 0)
    (B : ℕ → Matrix (Fin t) (Fin k) ℂ) (Q : ℕ → Matrix (Fin k) (Fin s) ℂ) :
    let A := fun n => directionMatrix a (H n) (Ψ n)
    let P := fun n => projectionMatrix (p n)
    (∀ i j, Moderate L u g (fun n => A n i j)) →
    MinorCorrection.FixedMinorGap L u g A →
    (∀ i j, Negligible L u g (fun n => (A n * B n) i j)) →
    (∀ i j, Moderate L u g (fun n => P n i j)) →
    (∀ i j, Moderate L u g (fun n => Q n i j)) →
    (∀ᶠ n in (L : Filter ℕ), Q n * (P n * B n) = 1) →
    ∀ᶠ n in (L : Filter ℕ), ∃ c : Fin k → Vec t,
      LinearIndependent ℂ (fun i => fderiv ℂ (p n) 0 (c i)) ∧
      ∀ i, tangent (Ψ n) (c i) ∈ parabolicSpace a (H n) := by
  intro A P hA hgap hres hP hQ hleft
  obtain ⟨b, row, col, hfull, hdet⟩ := hgap.exists_minor
  exact eventually_directions hu a H Ψ p hH B Q (fun _ => row) (fun _ => col) hfull
    (fun i j => hres (row i) j) (fun i j => hA (row i) (col j)) hdet hP hQ hleft

end Coordinates
end ZilberPink
