import ZilberPink.HodgeBases
import ZilberPink.UniformDetector

/-!
# An integer cost measured in a fixed marking

The cost is the least integer at least two bounding the entries
of integral bases in finitely many tensor constructions. It concerns
a single frame, with no estimate in terms of the base point's height.
-/

namespace ZilberPink.Coordinates.Tensor

open Set

variable {r : ℕ} (w : ℤ) (a : Fin r → ℤ) (B : Mat r) (m k : ℕ)

/-- All integral Hodge spaces of the indicated formats have small bases. -/
def HodgeBasisBound (H : ℕ) : Prop :=
  2 ≤ H ∧ ∀ j ≤ k, ∀ p : ℤ, BasisBound (hodgeVectors w a B m j p) H

private theorem exists_weight_bound : ∃ H : ℕ, ∀ p : ℤ,
    BasisBound (hodgeVectors w a B m k p) H := by
  classical
  choose h hh using fun s : Word r m k => exists_basisBound (hodgeVectors w a B m k (w * degree s))
  refine ⟨Finset.univ.sup h, fun p => ?_⟩
  by_cases he : ∃ s : Word r m k, w * degree s = p
  · obtain ⟨s, rfl⟩ := he
    exact (hh s).mono (Finset.le_sup (Finset.mem_univ s))
  refine ⟨0, Fin.elim0, linearIndependent_empty_type, fun i => i.elim0, fun i => i.elim0,
    fun v hv => ?_⟩
  have : v = 0 := by
    funext s
    by_contra hn
    exact he ⟨s, hv.2.2 s hn⟩
  rw [this]
  exact Submodule.zero_mem _

theorem exists_hodgeBasisBound : ∃ H, HodgeBasisBound w a B m k H := by
  choose h hh using fun j => exists_weight_bound w a B m j
  refine ⟨max 2 ((Finset.range (k + 1)).sup h), le_max_left _ _, fun j hj p => ?_⟩
  exact (hh j p).mono ((Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).trans
    (le_max_right _ _))

/-- Minimal common bound in this marking. -/
noncomputable def basisHeight : ℕ := by
  classical
  exact Nat.find (exists_hodgeBasisBound w a B m k)

theorem basisHeight_spec : HodgeBasisBound w a B m k (basisHeight w a B m k) := by
  classical
  exact Nat.find_spec (exists_hodgeBasisBound w a B m k)

theorem basisHeight_le {H : ℕ} (h : HodgeBasisBound w a B m k H) :
    basisHeight w a B m k ≤ H := by
  classical
  exact Nat.find_min' (exists_hodgeBasisBound w a B m k) h

/-- One pair of format bounds works for all frames with a rank and
character bound. The entries are controlled by the actual marked
Hodge basis cost in the smaller formats. -/
theorem uniform_detector_of_basisHeight (r b : ℕ) :
    ∃ m k : ℕ, ∀ (w : ℤ) (a : Fin r → ℤ), MatrixWords.characterDegree w a ≤ b →
      ∀ {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}, Polarized w a Q B →
        ∃ d : LineDetector (pointGroup w a B), d.m = m ∧ d.k ≤ 3 * k ∧
          ∀ s, ‖d.v s‖ ≤ basisHeight w a B m k := by
  obtain ⟨m, k, h⟩ := uniform_pointGroup_detector r b
  refine ⟨m, k, fun w a ha {Q B} hB => ?_⟩
  obtain ⟨D, hm, hk⟩ := h w a ha B hB.basis
  have hb := (basisHeight_spec w a B m k).2 D.k hk
  obtain ⟨d, hm', hk', hd⟩ := D.exists_small_of_basisBound hB (H := basisHeight w a B m k)
    (by rw [hm]; exact hb)
  exact ⟨d, hm'.trans hm, by omega, hd⟩

end ZilberPink.Coordinates.Tensor
