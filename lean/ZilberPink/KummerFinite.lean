import ZilberPink.KummerTwoRoots
import ZilberPink.KummerDistinct

/-!
# Rounding at a prescribed depth and degree

A local supply of deeper polynomial approximations
implies one monic Eisenstein approximation with
negative constant term.
-/

namespace ZilberPink.Precision.LineApprox

open Polynomial
noncomputable section

variable {m : ℕ} {t : ℂ} {D : ℝ} (hD : ((m:ℝ)+3)*(8+‖t‖) ≤ D)
include hD

theorem degree_le_D : (m:ℝ)+3 ≤ D :=
  (le_mul_of_one_le_right (by positivity) (by linarith [norm_nonneg t])).trans hD

theorem exists_majorant (ht : Real.exp (-D) ≤ ‖t‖) : Majorant (m+2) t (Real.exp D) := by
  have he : D ≤ Real.exp D := le_trans (by linarith) (Real.add_one_le_exp D)
  constructor
  · apply le_trans _ he
    nlinarith [norm_nonneg t,Nat.cast_nonneg (α:=ℝ) m]
  · push_cast
    linarith [degree_le_D hD]
  · calc
      _ ≤ (Real.exp ‖t‖)^(m+2) := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp ‖t‖]) _
      _ ≤ _ := by
        rw [← Real.exp_nat_mul,Real.exp_le_exp]
        push_cast
        linarith [norm_nonneg t,Nat.cast_nonneg (α:=ℝ) m]
  · have h := mul_le_mul_of_nonneg_left ht (Real.exp_pos D).le
    rwa [← Real.exp_add,add_neg_cancel,Real.exp_zero] at h

theorem exists_rounded_at_depth {B L : ℝ} (hB : 0 ≤ B) (hm : 2*B ≤ m) (hL : 10*D ≤ L)
    (ht : Real.exp (-D) ≤ ‖t‖)
    (h : ∀ s : ℂ, dist t s ≤ Real.exp (-(4*L)) → ∃ (f : Polynomial ℤ) (z : ℂ), Irreducible f ∧
      f.natDegree ≠ 0 ∧ size f ≤ B ∧ (poly f).eval z = 0 ∧ ‖s-z‖ < Real.exp (-(8*L))) :
    ∃ (q : Polynomial ℤ) (z : ℂ), q.natDegree < m+2 ∧ (perturbed (m+2) q).eval 0 < 0 ∧
      size (perturbed (m+2) q) ≤ 17*D ∧ (poly (perturbed (m+2) q)).eval z = 0 ∧ ‖t-z‖ < Real.exp (-L) := by
  have hv := degree_le_D hD
  have hd : 0 < D := by linarith
  let δ := Real.exp (-(4*L))
  have hδ : (2*B+1)*Real.exp (-(8*L)) ≤ δ := calc
    _ ≤ Real.exp (4*L) * Real.exp (-(8*L)) := by gcongr; linarith [Real.add_one_le_exp (4*L)]
    _ = _ := by rw [← Real.exp_add]; unfold δ; congr 1; ring
  obtain ⟨f,g,hf,hg,hc⟩ := exists_coprime_pair t (Real.exp_pos _) hB hδ h
  have he : (Real.exp D)^10*δ < (Real.exp (-L))^2 := by
    unfold δ
    rw [← Real.exp_nat_mul,← Real.exp_nat_mul,← Real.exp_add,Real.exp_lt_exp]
    push_cast
    linarith
  have hd' : f.natDegree + g.natDegree ≤ m := by
    have he : (f.natDegree:ℝ)+g.natDegree ≤ m := by
      linarith [degree_le_size hf.1.ne_zero,degree_le_size hg.1.ne_zero,hf.2.2.1,hg.2.2.1]
    exact_mod_cast he
  have hb (f : Polynomial ℤ) (hf : GoodFactor t δ B f) : Bounds (Real.exp D) 1 (poly f) := by
    intro i
    rw [pow_one]
    exact (coeff_le_exp hf.1.ne_zero i).trans (Real.exp_le_exp.mpr (by linarith [hf.2.2.1]))
  obtain ⟨q,z,hq,hn,hs,hz,ht⟩ := exists_rounded_root (exists_majorant hD ht) hc hg.2.1 hd' (hb f hf) (hb g hg)
    hf.2.2.2 hg.2.2.2 (Real.exp_pos _) (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)) he
  rw [Real.log_exp] at hs
  push_cast at hs
  exact ⟨q,z,hq,hn,by linarith,hz,ht⟩

end
end ZilberPink.Precision.LineApprox
