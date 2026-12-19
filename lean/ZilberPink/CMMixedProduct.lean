import ZilberPink.CMMixedSheet

/-!
# Symmetrizing the mixed Hecke difference
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace Delta

open CM

open UpperHalfPlane MatrixGroups
variable {N : ℕ}

def mixedProduct (N : ℕ) (c z : ℂ) : ℂ :=
  ∏ x ∈ triangularIndices N, (c - mixedSheet N x z)

theorem mixedProduct_eq (hN : 0 < N) (c z : ℂ) :
    mixedProduct N c z = ∏ A : Rep N, (c - mixed N (J z) (J (frac A.mat z))) := by
  rw [mixedProduct,triangularIndices,Finset.prod_image (Rep.triple_injective hN).injOn]
  apply Finset.prod_congr rfl
  intro A _
  obtain ⟨h₁,h₂,h₃⟩ := A.entries hN
  simp [mixedSheet,triangle,frac,row,A.low,← h₁,← h₂,← h₃]

theorem mixedProduct_action (hN : 0 < N) (c : ℂ) (g : SL(2,ℤ)) (z : ℍ) :
    mixedProduct N c (↑(g • z)) = mixedProduct N c z := by
  obtain ⟨e,he⟩ := Rep.exists_perm hN g
  have hg : 0 < (g : MatZ).det := by rw [g.property]; exact zero_lt_one
  rw [mixedProduct_eq hN c,mixedProduct_eq hN c,
    ← Equiv.prod_comp e (fun A => c - mixed N (J z) (J (frac A.mat z)))]
  apply Finset.prod_congr rfl
  intro A _
  obtain ⟨a,ha⟩ := he A
  rw [modular_J.action,← frac_smul,← CM.frac_mul _ hg z.im_pos,ha,modular_J.frac_mul a ((e A).det_pos hN) z.im_pos]

theorem modular_mixedProduct (hN : 0 < N) (c : ℂ) : Modular (mixedProduct N c) := by
  constructor
  · intro z hz
    rw [show mixedProduct N c = _ from funext (mixedProduct_eq hN c)]
    refine Finset.analyticAt_fun_prod _ fun A _ => ?_
    have h := modular_J.analytic z hz
    have k : AnalyticAt ℂ (fun y => J (frac A.mat y)) z :=
      (modular_J.analytic _ (frac_pos (A.det_pos hN) hz)).comp (analytic_frac (A.det_pos hN) hz)
    exact analyticAt_const.sub (((h.pow N).sub k).mul (h.sub (k.pow N)))
  · intro z hz
    have he := mixedProduct_action hN c ModularGroup.S ⟨z,hz⟩
    rw [modular_S_smul] at he
    simpa [neg_div] using he
  · intro z hz
    have he := mixedProduct_action hN c ModularGroup.T ⟨z,hz⟩
    rw [modular_T_smul] at he
    simpa [add_comm] using he

end Delta
end
end ZilberPink.Legendre
