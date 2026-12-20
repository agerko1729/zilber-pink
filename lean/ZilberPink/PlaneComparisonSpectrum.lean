import ZilberPink.LogDegreeVariation
import ZilberPink.AVSEigenvalue

/-!
# Disjoint spectra after an integral shift

Normalized residues have rational eigenvalues in the same
half-open interval. A positive integral shift gives disjoint
spectra, even after a field automorphism.
-/

namespace ZilberPink.Coordinates.LogDegree

open Matrix HodgeMinors
noncomputable section

variable {r : ℕ} {A B T : Mat r}

def UnitSpectrum (A : Mat r) : Prop :=
  ∀ (v : Vec r) (c : ℂ), v ≠ 0 → A.mulVec v = c • v → ∃ a : ℚ, 0 ≤ a ∧ a < 1 ∧ c = a

theorem unitSpectrum_of_normalized (h : Residue.Normalized A) : UnitSpectrum (turn⁻¹ • A) := by
  intro v c hv he
  have hh : A.mulVec v = (turn*c) • v := by
    rw [← smul_smul,← he,smul_mulVec,smul_smul,mul_inv_cancel₀ turn_ne,one_smul]
  obtain ⟨x,hx,hx',he⟩ := h v _ hv hh
  exact ⟨x,hx,hx',mul_left_cancel₀ turn_ne he⟩

theorem UnitSpectrum.conjugate (h : UnitSpectrum A) {K : Mat r} (hk : K.det ≠ 0) :
    UnitSpectrum (K⁻¹*A*K) := by
  have hn := isUnit_iff_ne_zero.mpr hk
  intro v c hv he
  have hi : K.mulVec v ≠ 0 := by
    intro hz
    have hh := congrArg K⁻¹.mulVec hz
    rw [mulVec_mulVec,nonsing_inv_mul _ hn,one_mulVec,mulVec_zero] at hh
    exact hv hh
  refine h _ c hi ?_
  have hh := congrArg K.mulVec he
  rw [mulVec_mulVec,mul_assoc,mul_nonsing_inv_cancel_left _ _ hn,mulVec_smul] at hh
  rwa [mulVec_mulVec]

theorem UnitSpectrum.map (h : UnitSpectrum A) (σ : ArithmeticAut) : UnitSpectrum (A.map σ) := by
  intro v c hv he
  have hu : σ.symm ∘ v ≠ 0 := by
    intro hn
    apply hv
    funext i
    simpa only [Function.comp_apply,Pi.zero_apply,σ.apply_symm_apply,map_zero] using congrArg σ (congrFun hn i)
  have hm : A.mulVec (σ.symm ∘ v) = σ.symm c • (σ.symm ∘ v) := by
    funext i
    simpa only [mulVec,dotProduct,map_sum,map_mul,Matrix.map_apply,σ.symm_apply_apply,
      Function.comp_apply,Pi.smul_apply,smul_eq_mul] using congrArg σ.symm (congrFun he i)
  obtain ⟨a,ha,hb,hc⟩ := h _ _ hu hm
  exact ⟨a,ha,hb,by simpa only [σ.apply_symm_apply,map_ratCast] using congrArg σ hc⟩

theorem UnitSpectrum.intertwiner (hA : UnitSpectrum A) (hB : UnitSpectrum B)
    {n : ℕ} (hn : 0 < n) (he : (n:ℂ) • T + B*T - T*A = 0) : T = 0 := by
  by_contra ht
  have hk : ((n:ℂ) • (1 : Mat r) + B) * T = (1:ℂ) • (T*A) := by
    rw [add_mul,smul_mul_assoc,one_mul,one_smul]
    exact sub_eq_zero.mp he
  obtain ⟨c,hc,hd⟩ := Arithmetic.scaled_intertwiner_eigenvalue _ _ _ one_ne_zero ht hk
  obtain ⟨v,hv⟩ := hc.exists_hasEigenvector
  obtain ⟨u,hu⟩ := hd.exists_hasEigenvector
  obtain ⟨a,_,ha,ha'⟩ := hA v c hv.2 hv.apply_eq_smul
  have h : B.mulVec u = (c-(n:ℂ)) • u := by
    have h' := hu.apply_eq_smul
    change ((n:ℂ) • (1 : Mat r) + B).mulVec u = (1*c) • u at h'
    rw [add_mulVec,smul_mulVec,one_mulVec,one_mul] at h'
    rw [sub_smul,← h',add_sub_cancel_left]
  obtain ⟨b,hb,_,hb'⟩ := hB u _ hu.2 h
  rw [ha'] at hb'
  have hh : a - (n:ℚ) = b := by exact_mod_cast hb'
  have hp : (1:ℚ) ≤ n := by exact_mod_cast hn
  linarith

end
end ZilberPink.Coordinates.LogDegree
