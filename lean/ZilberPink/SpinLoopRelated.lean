import ZilberPink.SpinLoopAxis

/-! Two fundamental frames satisfying the correspondence constrain their changes of basis. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Infinitesimal Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {j : Fin 3} {G U : Mat 3} {H V : Mat 2}

private theorem axis_col (hd : (H⁻¹) 1 0 ≠ 0) :
    (sym H⁻¹).col 0 = ((H⁻¹) 1 0)^2 • axis (tau H) := by
  funext i
  fin_cases i <;> simp [sym,col,axis,tau] <;> field_simp

private theorem Related.axis_vanish (he : Related j G H) (hd : (H⁻¹) 1 0 ≠ 0) {i : Fin 3} (hi : i ≠ j) :
    G.mulVec (axis (tau H)) i = 0 := by
  have h : G.mulVec ((sym H⁻¹).col 0) i = 0 := he i hi
  rw [axis_col hd,mulVec_smul,Pi.smul_apply,smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero _ hd)

theorem Related.axis_preserved (he : Related j G H) (hf : Related j (G*U) (H*V))
    (hd : (H⁻¹) 1 0 ≠ 0) (hG : G.det ≠ 0) :
    ∃ c : ℂ, (U * sym V⁻¹).mulVec (axis (tau H)) = c • axis (tau H) := by
  let T := U * sym V⁻¹
  let u := axis (tau H)
  have ht : Related j (G*T) H := by
    simpa only [Related,T,Matrix.mul_inv_rev,sym_mul,mul_assoc] using hf
  have hi : Injective G.mulVec := by
    intro a b h
    simpa only [mulVec_mulVec,nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG),one_mulVec] using congrArg G⁻¹.mulVec h
  have hn : G.mulVec u j ≠ 0 := by
    intro h
    apply axis_ne (tau H)
    apply hi
    rw [mulVec_zero]
    funext i
    rcases eq_or_ne i j with rfl|hne
    · exact h
    exact he.axis_vanish hd hne
  refine ⟨(G*T).mulVec u j / G.mulVec u j, hi ?_⟩
  rw [mulVec_mulVec,mulVec_smul]
  funext i
  change (G*T).mulVec u i = _ * G.mulVec u i
  rcases eq_or_ne i j with rfl|hne
  · exact (div_mul_cancel₀ _ hn).symm
  rw [he.axis_vanish hd hne,ht.axis_vanish hd hne,mul_zero]

end
end ZilberPink.Fuchsian.SpinSquare
