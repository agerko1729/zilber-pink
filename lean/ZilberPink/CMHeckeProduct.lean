import ZilberPink.CMHeckePermutation
import ZilberPink.CMHeckeModular

/-!
# Galois transport of the whole modular product at positive determinant

The indexing includes imprimitive matrices and retains multiplicities.
-/

namespace ZilberPink.Legendre.CM

open Delta UpperHalfPlane MatrixGroups
noncomputable section

def heckeProduct (N : ℕ) (c z : ℂ) := ∏ A : Rep N, (c-J (frac A.mat z))

variable {N : ℕ} (hN : 0 < N) (c : ℂ)
include hN

private theorem hecke_action (g : SL(2,ℤ)) (z : ℍ) :
    heckeProduct N c (↑(g • z)) = heckeProduct N c z := by
  obtain ⟨e,he⟩ := Rep.exists_perm hN g
  have hg : 0 < (g : MatZ).det := by rw [g.property]; exact zero_lt_one
  rw [heckeProduct,heckeProduct,← Equiv.prod_comp e (fun A => c - J (frac A.mat z))]
  apply Finset.prod_congr rfl
  intro A _
  obtain ⟨a,ha⟩ := he A
  rw [← frac_smul,← CM.frac_mul _ hg z.im_pos,ha,modular_J.frac_mul a ((e A).det_pos hN) z.im_pos]

theorem modular_heckeProduct : Modular (heckeProduct N c) := by
  constructor
  · intro z hz
    unfold heckeProduct
    refine Finset.analyticAt_fun_prod _ fun A _ => analyticAt_const.sub ?_
    exact (modular_J.analytic _ (frac_pos (A.det_pos hN) hz)).comp (analytic_frac (A.det_pos hN) hz)
  · intro z hz
    have he := hecke_action hN c ModularGroup.S ⟨z,hz⟩
    rw [modular_S_smul] at he
    simpa [neg_div] using he
  intro z hz
  have he := hecke_action hN c ModularGroup.T ⟨z,hz⟩
  rw [modular_T_smul] at he
  simpa [add_comm] using he

private theorem triangle_eq (A : Rep N) :
    frac A.mat = triangle A.triple.1 A.triple.2.1 A.triple.2.2 := by
  obtain ⟨h₁,h₂,h₃⟩ := A.entries hN
  ext z
  simp [triangle,frac,row,A.low,← h₁,← h₂,← h₃]

theorem paired_heckeProduct (σ : ℂ ≃+* ℂ) :
    PairedLaurent N σ (heckeProduct N c) (heckeProduct N (σ c)) := by
  obtain ⟨e,he⟩ := Rep.galois_perm hN σ
  have h (A : Rep N) : PairedLaurent N σ (J ∘ frac A.mat) (J ∘ frac (e A).mat) := by
    obtain ⟨ha,hd,hb⟩ := he A
    rw [triangle_eq hN,triangle_eq hN,ha,hd]
    unfold Rep.phase at hb
    rw [hd] at hb
    exact paired_triangle hN (A.triple_prop hN).1 hb.symm
  have hk : heckeProduct N (σ c) = fun z => ∏ A : Rep N, (σ c - J (frac (e A).mat z)) := by
    ext z
    exact (Equiv.prod_comp e (fun A => σ c - J (frac A.mat z))).symm
  rw [hk]
  exact PairedLaurent.prod (fun A => (h A).const_sub hN c) Finset.univ

theorem map_heckeProduct {σ : ℂ ≃+* ℂ} {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    (he : σ (J z) = J w) : σ (heckeProduct N c z) = heckeProduct N (σ c) w :=
  (paired_heckeProduct hN c σ).modular_value hN (modular_heckeProduct hN c)
    (modular_heckeProduct hN (σ c)) hz hw he

end
end ZilberPink.Legendre.CM
