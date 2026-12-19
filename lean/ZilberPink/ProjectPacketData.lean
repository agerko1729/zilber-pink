import ZilberPink.ProjectPacketReverse
import ZilberPink.ProjectPacketRadius

/-!
# Two approximations in the bounded affine chart
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster

open Polynomial
noncomputable section
open scoped NumberField

theorem data_turn {m : ℕ} {t : ℂ} {D : ℝ} (hD : ((m:ℝ)+3)*(8+‖turn t t‖) ≤ D)
    {B L : ℝ} (hB : 0 ≤ B) (hm : 2*B ≤ m) (hL : 10*D ≤ L)
    (ht : Real.exp (-D) ≤ ‖turn t t‖) (h₀ : 32 ≤ L)
    (h : ∀ s : ℂ, dist t s ≤ Real.exp (-(4*L)) → ∃ (f : Polynomial ℤ) (z : ℂ), Irreducible f ∧
      f.natDegree ≠ 0 ∧ size f ≤ B ∧ (poly f).eval z = 0 ∧ ‖s-z‖ < Real.exp (-(8*L))) :
    Data m (turn t t) (Real.exp (-(2*L))) (Real.exp D) := by
  have hv := degree_le_D hD
  have hd : 0 < D := by linarith
  let δ := Real.exp (-(4*L))
  have hδ : (2*B+1)*Real.exp (-(8*L)) ≤ δ := calc
    _ ≤ Real.exp (4*L) * Real.exp (-(8*L)) := by gcongr; linarith [Real.add_one_le_exp (4*L)]
    _ = _ := by rw [← Real.exp_add]; unfold δ; congr 1; ring
  obtain ⟨f,g,hf,hg,hc⟩ := exists_coprime_pair t (Real.exp_pos _) hB hδ h
  have hd' : f.natDegree + g.natDegree ≤ m := by
    have he : (f.natDegree:ℝ)+g.natDegree ≤ m := by
      linarith [degree_le_size hf.1.ne_zero,degree_le_size hg.1.ne_zero,hf.2.2.1,hg.2.2.1]
    exact_mod_cast he
  have hb (f : Polynomial ℤ) (hf : GoodFactor t δ B f) : Bounds (Real.exp D) 1 (poly f) := by
    intro i
    rw [pow_one]
    exact (coeff_le_exp hf.1.ne_zero i).trans (Real.exp_le_exp.mpr (by linarith [hf.2.2.1]))
  have h₂ : (2:ℝ)^(m+2) ≤ Real.exp D := calc
    _ ≤ (Real.exp 1)^(m+2) := pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp 1]) _
    _ ≤ _ := by rw [← Real.exp_nat_mul,Real.exp_le_exp]; push_cast; linarith
  refine ⟨Real.exp_pos _,Real.exp_le_one_iff.mpr (by linarith),exists_majorant hD ht,h₂,?_⟩
  by_cases hs : ‖t‖ ≤ 1
  · have hr := exp_smaller (show -(4*L)+8 ≤ -(2*L) by linarith)
    have near (f : Polynomial ℤ) (hf : GoodFactor t δ B f) (hm : f.natDegree ≤ m) :
        Near m (Real.exp D) (turn t t) (Real.exp (-(2*L))) (poly f) := by
      obtain ⟨z,hz,hz'⟩ := hf.2.2.2
      refine ⟨by rw [degree_poly]; omega,hb f hf,z,hz,?_⟩
      rw [turn,if_pos hs,norm_sub_rev]
      exact hz'.trans (by unfold δ; linarith)
    exact ⟨f,g,hc,hg.2.1,hd',near f hf (by omega),near g hg (by omega)⟩
  have near (f : Polynomial ℤ) (hf : GoodFactor t δ B f) (hm : f.natDegree ≤ m) :
      f.reverse.natDegree ≠ 0 ∧ Near m (Real.exp D) (turn t t) (Real.exp (-(2*L))) (poly f.reverse) := by
    obtain ⟨z,hz,hz'⟩ := hf.2.2.2
    have ht' : Real.exp (-((2*L)/4)) ≤ ‖t‖ :=
      (Real.exp_le_one_iff.mpr (by linarith)).trans (le_of_not_ge hs)
    obtain ⟨hz'',hr⟩ := inverse_near (z:=z) (by linarith) ht' (by
      rw [show 2*(2*L) = 4*L by ring,norm_sub_rev]
      exact hz')
    refine ⟨reverse_degree hf.1.ne_zero hz'' hz,?_,reverse_bound (hb f hf),z⁻¹,(reverse_eval_zero hz'').mpr hz,?_⟩
    · rw [degree_poly]; exact f.reverse_natDegree_le.trans (by omega)
    simpa only [turn,if_neg hs] using hr.le
  obtain ⟨_,hf'⟩ := near f hf (by omega)
  obtain ⟨hd'',hg'⟩ := near g hg (by omega)
  exact ⟨f.reverse,g.reverse,reverse_coprime hf.1.ne_zero hc,hd'',
    (add_le_add f.reverse_natDegree_le g.reverse_natDegree_le).trans hd',hf',hg'⟩

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster
