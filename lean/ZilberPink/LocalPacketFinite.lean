import ZilberPink.LocalPacketRoot
import ZilberPink.LocalPacketSpan
import ZilberPink.LocalPacketPoint
import ZilberPink.KummerFinite

/-!
# Quantitative approximation at a prescribed prime of a number field
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket

open Polynomial
noncomputable section
open scoped NumberField

open Separation

def Source {E : CoeffField} (P : Ideal (𝓞 E)) (k m : ℕ) (z : ℂ) (H : ℝ) : Prop :=
  ∃ (c : 𝓞 E) (q : Polynomial (𝓞 E)), c ∈ P ∧ c ∉ P^2 ∧ q.natDegree < m ∧
    Measures (perturb m c k q) (Real.exp H) ∧ (view (embed (perturb m c k q))).eval z = 0

variable {m : ℕ} {t : ℂ} {D : ℝ} (hD : ((m:ℝ)+3)*(8+‖t‖) ≤ D)
include hD

theorem exists_rounded_at_depth {B L : ℝ} (hB : 0 ≤ B) (hm : 2*B ≤ m) (hL : 10*D ≤ L)
    (ht : Real.exp (-D) ≤ ‖t‖)
    (h : ∀ s : ℂ, dist t s ≤ Real.exp (-(4*L)) → ∃ (f : Polynomial ℤ) (z : ℂ), Irreducible f ∧
      f.natDegree ≠ 0 ∧ size f ≤ B ∧ (poly f).eval z = 0 ∧ ‖s-z‖ < Real.exp (-(8*L)))
    {E : CoeffField} [NumberField E] (hG : Gaussian.field ≤ E)
    {P : Ideal (𝓞 E)} (hP : P.IsPrime) {k : ℕ} (hk : 0 < k) (hk' : (k:𝓞 E) ∈ P)
    {A : ℝ} (hA : IntegralSpan E A) (hK : 2*(k:ℝ)^2 ≤ Real.exp D)
    (hE : (k:ℝ)^2*(Module.finrank ℚ E*A) ≤ Real.exp D) :
    ∃ z, Source P k (m+2) z (17*D) ∧ ‖t-z‖ < Real.exp (-L) := by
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
  obtain ⟨J,hJ,hJ'⟩ := exists_I hG
  obtain ⟨c,h₁,h₂,h₃⟩ := hA.small_generator hP hk.ne' hk'
  obtain ⟨q,z,hq,hs,hz,ht⟩ := exists_rounded_root (exists_majorant hD ht) (algebraMap E ℂ) hJ hJ'
    (fun σ => (h₃ σ).trans hE) hk hK hc hg.2.1 hd' (hb f hf) (hb g hg) hf.2.2.2 hg.2.2.2
    (Real.exp_pos _) (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (by linarith)) he
  have hx : Real.exp D ^ 17 = Real.exp (17*D) := (Real.exp_nat_mul D 17).symm
  refine ⟨z,⟨c,q,h₁,h₂,hq,hx ▸ hs,?_⟩,ht⟩
  rw [view,embed,Polynomial.map_map]
  exact hz

end
end ZilberPink.Precision.LineApprox.LocalPacket
