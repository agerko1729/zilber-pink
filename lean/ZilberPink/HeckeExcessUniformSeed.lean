import ZilberPink.HeckeExcessUniformKernel
import ZilberPink.HeckeExcessUniformRows
import ZilberPink.HeckeExcessRigidity

/-!
# Closure preserves a period relation of bounded degree
-/

namespace ZilberPink.Legendre.HeckeExcess

open Set Module MvPolynomial
noncomputable section
variable {k : ℕ}

def constrained (M : Submodule ℂ (PrimeChart.Pol k)) :=
  {G : Family k | ∃ p ∈ M, p ≠ 0 ∧ G ∈ graphs p}

theorem admissible_constrained (M : Submodule ℂ (PrimeChart.Pol k)) [FiniteDimensional ℂ M] :
    Admissible (constrained M) := by
  classical
  let B := finBasis ℂ M
  let J := Fin (finrank ℂ M)
  let p (j : J) := M.subtype (B j)
  have he (c : J → ℂ) : M.subtype (B.equivFun.symm c) = ∑ j, c j • p j := by
    rw [Basis.equivFun_symm_apply,map_sum]
    exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
  have hG (G) (h : G ∈ constrained M) : Together G ∧ Ratios G := by
    obtain ⟨_,_,_,h⟩ := h
    exact ⟨h.1,h.2.2⟩
  refine ⟨hG,fun b hb hg => ?_⟩
  have h₀ : constrained M ⊆ graphs 0 := by
    intro G h
    exact ⟨(hG G h).1,by simp [Vanishes],(hG G h).2⟩
  obtain ⟨G,hu,ht,_⟩ := Seed.recover_closure (closure_mono (image_mono h₀) hb) hg
  obtain ⟨f,hf⟩ := linear_tests p
  have hl : ∃ c : J → ℂ, c ≠ 0 ∧ ∀ n, ∑ i, c i * eval (Seed.read b) (f n i) = 0 := by
    apply closure_minimal _ (closed_kernel f) hb
    rintro _ ⟨H,⟨q,hq,hn,hh⟩,rfl⟩
    let c := B.equivFun ⟨q,hq⟩
    have hc : M.subtype (B.equivFun.symm c) = q := by simp [c]
    refine ⟨c,fun h => hn (by rw [←hc,h,map_zero,map_zero]),?_⟩
    rw [Seed.read_put,←hf,←he,hc]
    exact hh.2.1
  obtain ⟨c,hc,hv⟩ := hl
  refine ⟨G,hu,ht,M.subtype (B.equivFun.symm c),?_,?_⟩
  · intro h
    have hh : B.equivFun.symm c = 0 := Subtype.ext h
    exact hc (by rw [← B.equivFun.apply_symm_apply c,hh,map_zero])
  rw [he,hf,hu]
  exact hv

end
end ZilberPink.Legendre.HeckeExcess
