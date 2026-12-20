import ZilberPink.SpectrumCoverFraction

/-!
# Only transcendental real sites strictly between zero and one need be added
-/

namespace ZilberPink.ScottMotion

open Set Function Coordinates PathCover Fuchsian AffineLine
open Fuchsian.Infinitesimal.Equations.Filtered
noncomputable section

variable {P Q : Finset ℂ}

namespace RealSites

def InUnit (P : Finset ℂ) : Prop := Normalized P ∧ ∀ z ∈ P, z.re ∈ Icc 0 1

private def bridge : Polynomial ℚ := Polynomial.C 4 * Polynomial.X * (1-Polynomial.X)

private theorem eval_bridge (z : ℂ) : Belyi.value bridge z = 4*z*(1-z) := by
  simp [bridge,Belyi.value]

private theorem degree_bridge : 0 < bridge.natDegree := by
  by_contra! h
  have he := Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)
  have ht : Belyi.value bridge 0 = Belyi.value bridge 2 := by rw [he];simp [Belyi.value]
  norm_num [eval_bridge] at ht

private theorem critical_bridge {z : ℂ} (h : Belyi.value bridge.derivative z = 0) :
    Belyi.value bridge z = 1 := by
  simp [Belyi.value,bridge,Polynomial.derivative_mul] at h
  have he : z = 1/2 := by linear_combination -h/8
  norm_num [he,eval_bridge]

private theorem inside_bridge {t : ℝ} (h : t ∈ Icc 0 1) :
    ∃ x ∈ Icc (0:ℝ) 1, Belyi.value bridge (t:ℂ) = x := by
  refine ⟨4*t*(1-t),⟨mul_nonneg (mul_nonneg (by norm_num) h.1) (sub_nonneg.mpr h.2),?_⟩,?_⟩
  · nlinarith [sq_nonneg (2*t-1)]
  rw [eval_bridge]
  push_cast
  rfl

theorem of_unit (h : ∀ P, InUnit P → OmissionTest P) (P : Finset ℂ) : OmissionTest P := by
  apply of_nonnegative _ P
  intro S hs ht
  apply of_squeezed
  let T := insert 0 (insert 1 ((squeezed S).image (Belyi.value bridge)))
  have hv {x : ℂ} (hx : x ∈ T) : ∃ t ∈ Icc (0:ℝ) 1, x = t := by
    simp only [T,Finset.mem_insert,Finset.mem_image] at hx
    rcases hx with rfl|rfl|⟨z,hz,rfl⟩
    · exact ⟨0,by simp,rfl⟩
    · exact ⟨1,by simp,rfl⟩
    obtain ⟨u,hu,rfl⟩ := squeezed_range hs ht hz
    exact inside_bridge hu
  have hT : InUnit T := by
    refine ⟨⟨by simp [T],by simp [T],?_,?_⟩,?_⟩
    · intro x hx
      obtain ⟨t,_,rfl⟩ := hv hx
      rfl
    · intro x hx ha
      simp only [T,Finset.mem_insert,Finset.mem_image] at hx
      rcases hx with rfl|rfl|⟨z,hz,rfl⟩
      · exact .inl rfl
      · exact .inr rfl
      rcases squeezed_algebraic hs ht hz (Belyi.algebraic_of_value degree_bridge ha) with rfl|rfl|rfl <;>
        norm_num [eval_bridge]
    intro x hx
    obtain ⟨t,ht,rfl⟩ := hv hx
    exact ht
  apply (h T hT).of_pass (p:=bridge)
  refine ⟨degree_bridge,?_⟩
  rintro _ ⟨z,hz|hz,rfl⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hz))
  rw [critical_bridge hz];exact hT.1.2.1

end RealSites
end
end ZilberPink.ScottMotion
