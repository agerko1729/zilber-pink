import ZilberPink.DiskObstructionShift
import ZilberPink.DiskObstructionReduction
import ZilberPink.DiskObstructionSaving
import ZilberPink.DiskObstructionMatrix

/-!
# Descent of a polydisk obstruction by one dimension

A low head degree allows us to take the leading coefficient directly. Otherwise
elimination gains the small Taylor coefficients in the first rows of the Sylvester matrix.
-/

namespace ZilberPink.Precision.DiskObstruction

open Polynomial
noncomputable section

open Coordinates
variable {n : ℕ} {t : Vec (n+1)} {A B : ℝ}

theorem obstruction_step (ha : 128 ≤ A) (hb : 1 ≤ B) (hn : 8*((n:ℝ)+1) ≤ A)
    (ht : ∀ i, ‖t i‖ ≤ Real.exp B)
    (hl : ∀ f : ZPoly (n+1), f ≠ 0 → (f.totalDegree:ℝ) ≤ A^3 → height f ≤ A^7 →
      loss f t (B*A^16) ≤ B)
    (hi : Obstruction (Fin.tail t) (B*A^16) (A^16) B) :
    Obstruction t (B*A^16) A (B*A^15) := by
  have hA : 1 ≤ A := by linarith
  obtain ⟨hH,hBH⟩ := scale_le ha hb
  have hT i := (ht i).trans (Real.exp_le_exp.mpr hBH)
  refine obstruction_of_irreducible ha hb (by simpa using hn) ht ?_
  intro f hf hd hh
  let m := f.totalDegree
  let s := (poly f).natDegree
  have hm : (0:ℝ) < m := Nat.cast_pos.mpr hd
  have hs : s ≤ m := poly_degree f
  have h₀ := (height_iff hf.ne_zero).mp hh
  rcases le_or_gt (m:ℝ) (A^3) with hsmall|hlarge
  · have hg : height f ≤ A^7 := hh.trans (by rw [show A^7 = A^3*A^4 by ring]; gcongr)
    exact (hl f hf.ne_zero hsmall hg).trans
      ((le_mul_of_one_le_right (by linarith) (one_le_pow₀ hA)).trans
        (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hd)))
  obtain ⟨q,hq,hq₁,hq₂⟩ := exists_rows ha hlarge
  let D := (m:ℝ)*B*A^14/2
  rw [loss_iff hf.ne_zero hH hT]
  by_contra! hbad
  have h₁ (x : Vec n) (hx : x ∈ box (Fin.tail t) (Real.exp (-(B*A^16)))) (j : ℕ) (hj : j ≤ q) :
      ‖(shifted f x (t 0)).coeff j‖ ≤ Real.exp (-D) := by
    refine (shifted_small f hx hbad.le j).trans (Real.exp_le_exp.mpr ?_)
    refine le_trans ?_ (saving ha hb hm hq₁).1
    gcongr
  have h₂ (p : ZPoly n) (hp : p ≠ 0) (k : ℕ) (hk : p.totalDegree ≤ k)
      (hu : ∀ x ∈ box 0 1, ‖MvPolynomial.eval x (cast n p)‖ ≤ Real.exp ((k:ℝ)*A^16)) :
      ∃ x ∈ box (Fin.tail t) (Real.exp (-(B*A^16))),
        Real.exp (-((k:ℝ)*B)) ≤ ‖MvPolynomial.eval x (cast n p)‖ := by
    have he := hi p hp k hk ((height_iff hp).mpr (size_le zero_le_one hu))
    rw [loss_iff (t:=Fin.tail t) hp hH (fun i => hT i.succ)] at he
    obtain ⟨x,hx,he'⟩ := size_attains (cast n p) (Fin.tail t) (Real.exp_nonneg (-(B*A^16)))
    exact ⟨x,hx,he.trans_eq he'.symm⟩
  rcases lt_or_ge s q with hsq|hqs
  · have hp : (poly f).leadingCoeff ≠ 0 := by simpa [poly] using hf.ne_zero
    have hk : (poly f).leadingCoeff.totalDegree ≤ m := poly_coeff_degree f s
    obtain ⟨x,hx,he⟩ := h₂ _ hp m hk (fun x hx => by
      rw [leading_shift f x 0]
      refine ((shifted_unit f hx s).trans h₀).trans (Real.exp_le_exp.mpr ?_)
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA (by omega)) hm.le)
    rw [leading_shift f x (t 0)] at he
    exact (not_le_of_gt (Real.exp_lt_exp.mpr (saving ha hb hm hq₁).2)) (he.trans (h₁ x hx s hsq.le))
  have hsp := hq.trans_le hqs
  have hk : (res f).totalDegree ≤ 2*m^2 := degree_res _ hs (poly_coeff_degree f)
  have hu (x : Vec n) (hx : x ∈ box 0 1) :
      ‖MvPolynomial.eval x (cast n (res f))‖ ≤ Real.exp (((2*m^2:ℕ):ℝ)*A^16) := by
    rw [eval_res f hsp x 0]
    have hv := resultant_bound (D:=0) (Nat.zero_le s) hs ((shifted_degree f x 0).trans hs)
      (A:=(m:ℝ)*A^4) (by positivity) (fun i => (shifted_unit f hx i).trans h₀) (by simp)
    refine hv.trans (Real.exp_le_exp.mpr ?_)
    simpa using unit_cost (m:=(m:ℝ)) ha
  obtain ⟨x,hx,he⟩ := h₂ _ (nonzero_res hf hsp) _ hk hu
  have hx' : x ∈ box (Fin.tail t) 1 := fun i => (hx i).trans (Real.exp_le_one_iff.mpr (by linarith))
  have hr := resultant_bound hqs hs ((shifted_degree f x (t 0)).trans hs)
    (A:=(m:ℝ)*(A^4+4*((n:ℝ)+1)*B)) (by positivity) (shifted_large f hb ht hx' h₀)
    (fun i hj _ => h₁ x hx i hj)
  rw [eval_res f hsp x (t 0)] at he
  have he' := Real.exp_le_exp.mp (he.trans hr)
  push_cast at he'
  exact (not_le_of_gt (determinant_saving ha hb hm hn hq₂)) he'

end
end ZilberPink.Precision.DiskObstruction
