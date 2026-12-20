import ZilberPink.SpectrumCoverReal

/-!
# Normalization of all algebraic sites in a real configuration
-/

namespace ZilberPink.ScottMotion

open Set Function Coordinates PathCover Fuchsian AffineLine
open Fuchsian.Infinitesimal.Equations.Filtered
noncomputable section

variable {P Q : Finset ℂ}

namespace RealSites

def Normalized (P : Finset ℂ) : Prop :=
  0 ∈ P ∧ 1 ∈ P ∧ AllReal P ∧ ∀ z ∈ P, IsAlgebraic ℚ z → z = 0 ∨ z = 1

private theorem eval_real (p : Polynomial ℚ) {z : ℂ} (hz : z.im = 0) : (Belyi.value p z).im = 0 := by
  apply Complex.conj_eq_iff_im.mp
  unfold Belyi.value
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq]
  | monomial k a =>
    rw [←Polynomial.C_mul_X_pow_eq_monomial,map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,
      map_mul,map_pow,Complex.conj_eq_iff_im.mpr hz]
    simp

theorem normalized_target (hP : AllReal P) :
    ∃ (Q : Finset ℂ) (p : Polynomial ℚ), Normalized Q ∧ Belyi.Pass p (P : Set ℂ) (Q : Set ℂ) := by
  classical
  let S := P.filter (IsAlgebraic ℚ)
  obtain ⟨p,hp⟩ := Belyi.exists_polynomial S (fun _ hz => (Finset.mem_filter.mp hz).2)
  let Q := insert 0 (insert 1 (P.image (Belyi.value p)))
  have he {z} (hz : z ∈ ({0,1} : Set ℂ)) : z ∈ Q := by rcases hz with rfl|rfl <;> simp [Q]
  refine ⟨Q,p,⟨by simp [Q],by simp [Q],?_,?_⟩,hp.1,?_⟩
  · intro z hz
    simp only [Q,Finset.mem_insert,Finset.mem_image] at hz
    rcases hz with rfl|rfl|⟨x,hx,rfl⟩
    · rfl
    · rfl
    exact eval_real _ (hP x hx)
  · intro z hz h
    simp only [Q,Finset.mem_insert,Finset.mem_image] at hz
    rcases hz with rfl|rfl|⟨x,hx,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    exact hp.mem (.inl (Finset.mem_filter.mpr ⟨hx,Belyi.algebraic_of_value hp.1 h⟩))
  rintro _ ⟨x,hx|hx,rfl⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx))
  exact he (hp.mem (.inr hx))

theorem of_normalized (h : ∀ P, Normalized P → OmissionTest P) (P : Finset ℂ) :
    OmissionTest P := by
  apply of_real _ P
  intro S hs
  obtain ⟨T,p,ht,hp⟩ := normalized_target hs
  exact (h T ht).of_pass hp

end RealSites
end
end ZilberPink.ScottMotion
