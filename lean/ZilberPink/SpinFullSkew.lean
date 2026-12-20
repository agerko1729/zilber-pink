import ZilberPink.TransportAdjointSkew
import ZilberPink.GradingOrbit

/-!
# Dimensions of Lie spaces preserving symmetric forms

Multiplying by the form and retaining strictly upper triangular
entries is injective on every space of infinitesimal isometries.
-/

namespace ZilberPink.Coordinates

open Set Matrix Module
noncomputable section
namespace SpinFull

variable {r : ℕ}

abbrev Upper (r : ℕ) := {ij : Fin r × Fin r // ij.1 < ij.2}

theorem finrank_skew (S : Mat r) (hu : IsUnit S.det) (hs : S.transpose = S) (L : Submodule ℂ (Mat r))
    (hL : ∀ T ∈ L, T.transpose * S = -(S*T)) :
    finrank ℂ L ≤ Fintype.card (Upper r) := by
  let f : L →ₗ[ℂ] (Upper r → ℂ) :=
    { toFun := fun T ij => (S*T.val) ij.val.1 ij.val.2
      map_add' := by intros;ext;rw [Submodule.coe_add,mul_add];rfl
      map_smul' := by intros;ext;rw [Submodule.coe_smul,mul_smul_comm];rfl }
  have hi : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro T hT
    have ha (i j : Fin r) (hij : i < j) : (S*T.val) i j = 0 :=
      congrFun hT ⟨(i,j),hij⟩
    have hh : (S*T.val).transpose = -(S*T.val) := by
      rw [transpose_mul,hs,hL _ T.property]
    have he : S*T.val = 0 := by
      ext i j
      have hd : (S*T.val) j i = -(S*T.val) i j := congrArg (fun A : Mat r => A i j) hh
      rcases lt_trichotomy i j with h | rfl | h
      · exact ha _ _ h
      · have heq := eq_neg_iff_add_eq_zero.mp hd
        rw [←two_mul] at heq
        exact (mul_eq_zero.mp heq).resolve_left two_ne_zero
      rw [ha j i h] at hd
      exact neg_eq_zero.mp hd.symm
    apply Subtype.ext
    simpa only [←mul_assoc,nonsing_inv_mul _ hu,one_mul,mul_zero,Submodule.coe_zero] using
      congrArg (fun A => S⁻¹*A) he
  simpa only [finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi

theorem card_two (hr : r ≤ 2) : Fintype.card (Upper r) ≤ 1 := by
  interval_cases r <;> decide

theorem card_three : Fintype.card (Upper 3) = 3 := by decide

theorem form_symm {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}
    (hB : Polarized w a Q B) (hw : w = 0) :
    (Q.map (algebraMap ℚ ℂ)).transpose = Q.map (algebraMap ℚ ℂ) := by
  have he : Q.transpose = Q := by
    ext i j
    simpa only [hw,zpow_zero,one_mul,transpose_apply] using hB.parity j i
  exact congrArg (fun S => S.map (algebraMap ℚ ℂ)) he

end SpinFull
end
end ZilberPink.Coordinates
