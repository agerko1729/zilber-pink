import ZilberPink.FrickeBlockSpectrum

/-!
# Spectra of squares and inverses
-/

namespace ZilberPink.Fuchsian.MixedWords

open Coordinates Matrix Infinitesimal Set Module
noncomputable section

variable {r : ℕ} {T A : Mat r}

def Spectral (T : Mat r) : Prop := ∀ c, T.charpoly.IsRoot c → IsAlgebraic ℚ c

private theorem vector {c : ℂ} (h : T.charpoly.IsRoot c) :
    ∃ v, v ≠ 0 ∧ T.mulVec v = c • v := by
  have he : Module.End.HasEigenvalue T.mulVecLin c := by
    rwa [Module.End.hasEigenvalue_iff_isRoot_charpoly,Matrix.charpoly_mulVecLin]
  obtain ⟨v,hv⟩ := he.exists_hasEigenvector
  exact ⟨v,hv.2,hv.apply_eq_smul⟩

theorem Spectral.square (h : Spectral T) : Spectral (T*T) := by
  intro u hu
  obtain ⟨v,hv,he⟩ := vector hu
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq u (by decide : 0 < 2)
  let w := T.mulVec v + t • v
  have hk : IsAlgebraic ℚ t := by
    by_cases hn : w = 0
    · have hg : T.mulVec v = (-t) • v := by rw [neg_smul];exact eq_neg_of_add_eq_zero_left hn
      simpa only [neg_neg] using (h (-t) (root_of_vector hv hg)).neg
    refine h t (root_of_vector hn ?_)
    unfold w
    rw [mulVec_add,mulVec_smul,mulVec_mulVec,he,smul_add,smul_smul,← pow_two,ht,add_comm]
  rw [← ht];exact hk.pow 2

theorem Spectral.inverse (h : Spectral T) (hA : T*A=1) : Spectral A := by
  intro c hc
  obtain ⟨v,hv,he⟩ := vector hc
  have hf : v = c • T.mulVec v := by
    rw [← mulVec_smul,← he,mulVec_mulVec,hA,one_mulVec]
  have hn : c ≠ 0 := by rintro rfl; rw [zero_smul] at hf; exact hv hf
  have hg : T.mulVec v = c⁻¹ • v := by
    conv_rhs => rw [hf,smul_smul,inv_mul_cancel₀ hn,one_smul]
  simpa only [inv_inv] using (h c⁻¹ (root_of_vector hv hg)).inv

theorem Spectral.trace (h : Spectral T) : IsAlgebraic ℚ T.trace := by
  let E : ComplexEmbedding r r := ⟨1,1,mul_one _⟩
  have he : E.l T = T := by simp [ComplexEmbedding.l_apply,E]
  have hk : E.Preserves T := by rw [ComplexEmbedding.Preserves,he];simp [E]
  exact he ▸ (FrickeBlock.algebraic_block E hk h).1

variable {G : Type*} [Group G] (ρ : G →* Mat r) {g : G}

def Known (g : G) : Prop := IsAlgebraic ℚ (ρ g).trace ∧ IsAlgebraic ℚ (ρ (g*g)).trace

def circuit (a b : G) := a*b*a⁻¹*b⁻¹

theorem spectral_inv (h : Spectral (ρ g)) : Spectral (ρ g⁻¹) :=
  h.inverse (by rw [← map_mul,mul_inv_cancel,map_one])

theorem spectral_twice (h : Spectral (ρ g)) : Spectral (ρ (g*g)) := by rw [map_mul];exact h.square

theorem known_of_spectral (h : Spectral (ρ g)) : Known ρ g :=
  ⟨h.trace,(spectral_twice ρ h).trace⟩

variable {ρ}

theorem Known.conj (h : Known ρ g) (x : G) : Known ρ (x*g*x⁻¹) := by
  have he (y : G) : (ρ (x*y*x⁻¹)).trace = (ρ y).trace := by
    rw [map_mul,trace_mul_comm,← map_mul,inv_mul_cancel_left]
  unfold Known
  rw [show x*g*x⁻¹*(x*g*x⁻¹)=x*(g*g)*x⁻¹ by group,he,he]
  exact h

theorem Known.cyclic {a b : G} (h : Known ρ (circuit a b)) : Known ρ (circuit b (a*b)⁻¹) := by
  rw [show circuit b (a*b)⁻¹ = (a*b)⁻¹*circuit a b*((a*b)⁻¹)⁻¹ by unfold circuit;group]
  exact h.conj _

end
end ZilberPink.Fuchsian.MixedWords
