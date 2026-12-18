import ZilberPink.MinorCorrection
import ZilberPink.Residue

/-!
# Negligible corrections of approximate kernel vectors

Moderate inverse entries and negligible residuals on the selected
rows yield a negligible correction. A minor of full rank which
is eventually invertible suffices to obtain vectors in the exact
kernels at every index. The selections may vary with the index.
-/

namespace ZilberPink.MinorCorrection

open Filter Precision

variable {I J : Type*} [Fintype J] {r : ℕ} {l : Filter ℕ} {u : ℕ → ℕ} {g : ℝ}
  {A : ℕ → Matrix I J ℂ} {v : ℕ → J → ℂ}
  {row : ℕ → Fin r → I} {col : ℕ → Fin r → J}

/-- Only the residuals at selected rows enter the correction. -/
theorem negligible_correction (hu : 0 ≤ g ∧ Tendsto u l atTop)
    (hres : ∀ i, Negligible l u g (fun n => (A n).mulVec (v n) (row n i)))
    (hinv : ∀ i j, Moderate l u g (fun n => ((A n).submatrix (row n) (col n))⁻¹ i j))
    (j : J) : Negligible l u g (fun n => correction (A n) (row n) (col n) (v n) j) := by
  classical
  let z := fun n => (((A n).submatrix (row n) (col n))⁻¹).mulVec ((A n).mulVec (v n) ∘ row n)
  have hz (t : Fin r) : Negligible l u g (fun n => z n t) :=
    Negligible.sum hu Finset.univ (fun i _ => (hinv t i).mul_negligible hu (hres i))
  have hs (t : Fin r) : Negligible l u g (fun n => (Pi.single (col n t) (z n t) : J → ℂ) j) := by
    apply (hz t).of_norm_le
    exact Eventually.of_forall fun n => by
      rw [Pi.single_apply]
      split <;> simp
  simpa only [correction, embed, Finset.sum_apply, z] using
    Negligible.sum hu Finset.univ (fun t _ => hs t)

/-- Choose exact kernel vectors at every index, including exceptional
indices where the minor does not have full rank. -/
theorem exists_exact_approximation (hu : 0 ≤ g ∧ Tendsto u l atTop)
    (hfull : ∀ᶠ n in l, (A n).rank = r ∧ ((A n).submatrix (row n) (col n)).det ≠ 0)
    (hres : ∀ i, Negligible l u g (fun n => (A n).mulVec (v n) (row n i)))
    (hinv : ∀ i j, Moderate l u g (fun n => ((A n).submatrix (row n) (col n))⁻¹ i j)) :
    ∃ w : ℕ → J → ℂ, (∀ n, (A n).mulVec (w n) = 0) ∧
      ∀ j, Negligible l u g (fun n => v n j - w n j) := by
  classical
  let w := fun n => if (A n).rank = r ∧ ((A n).submatrix (row n) (col n)).det ≠ 0 then
    corrected (A n) (row n) (col n) (v n) else 0
  refine ⟨w, ?_, ?_⟩
  · intro n
    unfold w
    split
    · rename_i h
      exact mulVec_corrected _ _ _ h.1 h.2 _
    · exact Matrix.mulVec_zero _
  · intro j
    apply (negligible_correction hu hres hinv j).congr
    filter_upwards [hfull] with n hn
    simp only [w, if_pos hn, corrected, Pi.sub_apply, sub_sub_cancel]

/-- Finitely many residual bounds remain valid under a varying
selection of rows. -/
theorem negligible_selected [Finite I] (hu : 0 ≤ g ∧ Tendsto u l atTop)
    (hres : ∀ i, Negligible l u g (fun n => (A n).mulVec (v n) i)) (i : Fin r) :
    Negligible l u g (fun n => (A n).mulVec (v n) (row n i)) :=
  Negligible.select hu hres (fun n => row n i)

end ZilberPink.MinorCorrection
