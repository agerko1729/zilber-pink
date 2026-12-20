import ZilberPink.HeckeNullRigid
import ZilberPink.IsogenyHeightIndex

/-!
# Integral certificates of fixed degree on a branch
-/

namespace ZilberPink.Legendre.HeckeLift

open Coordinates HeckeNull HeckeDrive
noncomputable section

def integralMap (A : CM.MatZ) : Quad := ![(A 0 0 : ℂ),A 0 1,A 1 0,A 1 1]

theorem rational_integralMap (A : CM.MatZ) : rational (integralMap A) := by
  intro i
  fin_cases i
  · exact ⟨A 0 0,by simp [integralMap]⟩
  · exact ⟨A 0 1,by simp [integralMap]⟩
  · exact ⟨A 1 0,by simp [integralMap]⟩
  · exact ⟨A 1 1,by simp [integralMap]⟩

theorem det_integralMap (A : CM.MatZ) : det (integralMap A) = (A.det:ℂ) := by
  simp [det,integralMap,Matrix.det_fin_two]

theorem integralMap_of_correspondence {n : ℕ} (hn : 0 < n) {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    (h : CM.Correspondence n (value z) (value w)) :
    ∃ A : CM.MatZ, det (integralMap A) ≠ 0 ∧ Relates (integralMap A) z w := by
  obtain ⟨A,hd,he⟩ := (CM.correspondence_iff_matches hn hz hw).mp h
  exact ⟨A,by rw [det_integralMap,hd];exact_mod_cast hn.ne',he.symm⟩

theorem degree_of_rational {M : Quad} (hr : rational M) (hd : det M ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ ∀ z w : ℂ, 0 < z.im → 0 < w.im → Relates M z w → CM.Correspondence n (value z) (value w) := by
  by_cases h : ∃ z w : ℂ, 0 < z.im ∧ 0 < w.im ∧ Relates M z w
  swap
  · exact ⟨1,zero_lt_one,fun z w hz hw he => (h ⟨z,w,hz,hw,he⟩).elim⟩
  obtain ⟨z,w,hz,hw,he⟩ := h
  let B : Mat 2 := !![M 0,M 1;M 2,M 3]
  have hB : B ≠ 0 := by
    have hh : B.det = det M := by simp [B,Matrix.det_fin_two,det]
    exact fun hn => hd (by rw [←hh,hn,Matrix.det_fin_two];simp)
  have hk : ∀ i j, ∃ c : ℚ, (c:ℂ) = B i j := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact hr 0
    · exact hr 1
    · exact hr 2
    · exact hr 3
  have hp : Matches B z w := he.symm
  obtain h₀ | ⟨e,he'⟩ := hp.zero_or_iso hz.ne' hw.ne' hk
  · exact (hB h₀).elim
  obtain ⟨d,A,hD,hA⟩ := e.exists_integral_multiple
  rw [he'] at hA
  have h₁ := IsogenyHeight.det_pos_of_match (hA.symm ▸ smul_ne_zero (Int.cast_ne_zero.mpr hD) hB) hz hw
    (hA.symm ▸ hp.scaled (d:ℂ))
  obtain ⟨n,hn⟩ := Int.eq_ofNat_of_zero_le h₁.le
  have hn' : 0 < n := Nat.cast_pos.mp (hn ▸ h₁)
  refine ⟨n,hn',fun a b ha hb he => (CM.correspondence_iff_matches hn' ha hb).mpr ⟨A,hn,?_⟩⟩
  rw [hA]
  exact (show Matches B a b from he.symm).scaled _

end
end ZilberPink.Legendre.HeckeLift
