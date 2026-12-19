import ZilberPink.WeilBandGrade

/-! # Applying arbitrary functions of the Hodge index difference -/

namespace ZilberPink.Coordinates.WeilBand

open Matrix SplitLimit
noncomputable section

variable {r : ℕ} {g : Scale r} {N B : Mat r} {w : ℤ} {a : Fin r → ℤ}

def mask (a : Fin r → ℤ) (B : Mat r) (f : ℤ → ℂ) (A : Mat r) :=
  B * Matrix.of (fun i j => f (a i - a j) * entries B A i j) * B⁻¹

theorem entries_mask (hB : B.det ≠ 0) (f : ℤ → ℂ) (A : Mat r) (i j : Fin r) :
    entries B (mask a B f A) i j = f (a i-a j)*entries B A i j := by
  rw [mask,entries_conj hB]
  rfl

variable (h : Graded g N (grade w a B)) (hB : B.det ≠ 0)

include h hB

theorem Graded.interpolation (s : Finset ℤ) {A : Family r} (ha : Band g N A)
    (hs : ∀ n i j, a i-a j ∉ s → entries B (A n) i j = 0) (f : ℤ → ℂ) :
    Band g N (fun n => mask a B f (A n)) := by
  induction s using Finset.induction generalizing A f with
  | empty =>
    have he : (fun n => mask a B f (A n)) = 0 := by
      funext n
      apply entries_injective hB
      ext i j
      rw [entries_mask hB,hs n i j (by simp),mul_zero]
      simp [entries]
    rw [he]
    exact band_zero g N
  | insert k s hk ih =>
    let U := (1/2:ℂ) • ad (grade w a B) A - (k:ℂ) • A
    have hu : Band g N U := ((h.closed ha).smul _).sub (ha.smul _)
    have he (n i j) : entries B (U n) i j = ((a i-a j-k:ℤ):ℂ) * entries B (A n) i j := by
      simp only [U,Pi.sub_apply,Pi.smul_apply,ad,entries_sub,entries_smul,Matrix.sub_apply,
        Matrix.smul_apply,smul_eq_mul,entries_grade_comm hB]
      push_cast
      ring
    have hs' (n i j) (hj : a i-a j ∉ s) : entries B (U n) i j = 0 := by
      rw [he]
      by_cases ht : a i-a j = k
      · simp [ht]
      rw [hs n i j (by simp [ht,hj]),mul_zero]
    let t (l : ℤ) := (f l - f k) / (l-k:ℤ)
    have hh : (fun n => mask a B f (A n)) = f k • A + (fun n => mask a B t (U n)) := by
      funext n
      apply entries_injective hB
      ext i j
      simp only [Pi.add_apply,Pi.smul_apply,entries_add,entries_smul,Matrix.add_apply,Matrix.smul_apply,
        smul_eq_mul,entries_mask hB,he]
      by_cases ht : a i-a j = k
      · simp [ht]
      have hv : ((a i-a j-k:ℤ):ℂ) ≠ 0 := Int.cast_ne_zero.mpr (sub_ne_zero.mpr ht)
      rw [← mul_assoc,show t _ * _ = _ from div_mul_cancel₀ _ hv]
      ring
    rw [hh]
    exact (ha.smul _).add (ih hu hs' t)

theorem Graded.mask {A : Family r} (ha : Band g N A) (f : ℤ → ℂ) :
    Band g N (fun n => mask a B f (A n)) := by
  let s := Finset.univ.image (fun i : Fin r × Fin r => a i.1-a i.2)
  exact h.interpolation hB s ha (fun _ i j he => (he (Finset.mem_image.mpr ⟨(i,j),Finset.mem_univ _,rfl⟩)).elim) f

end
end ZilberPink.Coordinates.WeilBand
