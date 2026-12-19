import ZilberPink.QTTest

/-!
# Pairwise Liouville estimates for the marked parameter points
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Separation
namespace Equation

/-- The height here is the field height, without division by the field degree. -/
def Scalar (d h : ℕ) (z : ℂ) : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ) (x : K),
    Module.finrank ℚ K ≤ d ∧ Height.mulHeight₁ x ≤ (2:ℝ)^h ∧ σ x = z

variable {d h : ℕ} {z w : ℂ}

def Clearing (d h : ℕ) (z : ℂ) : Prop :=
  ∃ (L : CoeffField) (_ : NumberField L) (N : ℕ),
    Module.finrank ℚ L ≤ d ∧ 0 < N ∧ N ≤ 2^h ∧ Clear L N h z

theorem Scalar.clear (hz : Scalar d h z) : Clearing d h z := by
  obtain ⟨K,hK,hF,σ,x,hd,hx,rfl⟩ := hz
  letI := hK
  letI := hF
  let L := σ.toRatAlgHom.fieldRange
  let e : K ≃ₐ[ℚ] L := AlgEquiv.ofInjective σ.toRatAlgHom σ.injective
  have : FiniteDimensional ℚ L := e.toLinearEquiv.finiteDimensional
  have : NumberField L := NumberField.of_module_finite ℚ L
  obtain ⟨N,hn,hN,hc⟩ := clear_of_height e.toRingEquiv.toRingHom hx
  exact ⟨L,inferInstance,N,e.toLinearEquiv.finrank_eq.symm.le.trans hd,hn,hN,hc⟩

private theorem clear_neg {L : CoeffField} {N : ℕ} (hz : Clear L N h z) : Clear L N h (-z) := by
  obtain ⟨x,rfl,he,hx⟩ := hz
  exact ⟨-x,rfl,by rw [mul_neg]; exact he.neg,fun σ => by rw [map_neg,norm_neg]; exact hx σ⟩

def pairCost (d h : ℕ) := d*d + (h+h+(h+1))*(d*d) + 1

theorem Clearing.gap (hz : Clearing d h z) (hw : Clearing d h w) (hne : z ≠ w) :
    (2:ℝ)⁻¹^(pairCost d h) ≤ dist z w := by
  obtain ⟨L,hL,N,hl,hn,hN,hz⟩ := hz
  obtain ⟨F,hF,M,hf,hm,hM,hw⟩ := hw
  letI := hL
  letI := hF
  let J := L ⊔ F
  have : NumberField J := NumberField.of_module_finite ℚ J
  have h₁ : Clear J (N*M) h z := (hz.of_le le_sup_left).of_dvd (dvd_mul_right ..)
  have h₂ : Clear J (N*M) h w := (hw.of_le le_sup_right).of_dvd (dvd_mul_left ..)
  have hx := h₁.add (clear_neg h₂)
  rw [← sub_eq_add_neg] at hx
  have hh : N*M ≤ 2^(h+h) := by rw [pow_add]; exact Nat.mul_le_mul hN hM
  rw [dist_eq_norm]
  exact hx.lower (sub_ne_zero.mpr hne) (by positivity) hh
    ((IntermediateField.finrank_sup_le L F).trans (Nat.mul_le_mul hl hf))

theorem Clearing.size (hz : Clearing d h z) : ‖z‖ ≤ (2:ℝ)^h := by
  obtain ⟨L,_,_,_,_,_,x,rfl,_,hx⟩ := hz
  exact hx (algebraMap L ℂ)

theorem Clearing.mono {d' h' : ℕ} (hz : Clearing d h z) (hd : d ≤ d') (hh : h ≤ h') :
    Clearing d' h' z := by
  obtain ⟨L,hL,N,hl,hn,hN,hz⟩ := hz
  exact ⟨L,hL,N,hl.trans hd,hn,hN.trans (Nat.pow_le_pow_right (by decide) hh),hz.mono hh⟩

end Equation

end
end ZilberPink.Energy.Characters
