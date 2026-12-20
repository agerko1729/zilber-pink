import ZilberPink.FrickeSpinFrame
import ZilberPink.MeridianLimitConjugate
import ZilberPink.TransportAdjointSkew

/-!
# Orthogonality of the ordinary returns of conjugated rank-three systems
-/

namespace ZilberPink.Fuchsian.FrickeSpin

open Matrix Coordinates AffineLine PathCover ConjugateReturn
open scoped Matrix.Norms.Frobenius
noncomputable section

theorem rank_three_symmetric {w : ℤ} {a : Fin 3 → ℤ} {Q : Matrix (Fin 3) (Fin 3) ℚ} {B : Mat 3}
    (h : Polarized w a Q B) : Q.transpose = Q := by
  let c := (-1:ℚ)^w
  have he : Q.transpose = c • Q := Matrix.ext fun i j => h.parity j i
  have ht := congrArg Matrix.det he
  rw [det_transpose,det_smul,Fintype.card_fin] at ht
  have hc : c^2 = 1 := by unfold c;rw [pow_two,← mul_zpow];norm_num
  rw [show c^3 = c by rw [pow_succ,hc,one_mul]] at ht
  have hu : c = 1 := mul_right_cancel₀ h.nondegenerate (ht.symm.trans (one_mul _).symm)
  rw [he,hu,one_smul]

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}

theorem monodromy_isometries (z : Space P) : V.algebraicMonodromy z ⊆ formIsometries (V.Q z) := by
  apply matrixClosure_le _ (rational_formIsometries _)
  rintro _ ⟨γ,rfl⟩
  exact ⟨(V.transportChange γ).det_left_ne_zero,(pairing_isometry_iff _ _ _).mp (V.transportChange_isometry γ)⟩

theorem ordinary_algebraic (x : punctured P) (g : FundamentalGroup (punctured P) x) :
    IsAlgebraic ℚ (V.loopMatrices (classicalLine P) x g).trace := by
  obtain ⟨U,hU⟩ := V.loopMatrices_integral (classicalLine P) x g
  rw [← hU]
  change IsAlgebraic ℚ (∑ i, (U i i : ℂ))
  rw [← Int.cast_sum]
  change IsAlgebraic ℚ (U.trace : ℂ)
  simpa using isAlgebraic_algebraMap (A:=ℂ) (U.trace:ℚ)

theorem orthogonal_conjugate {V : Variation (model P) 3} {A : ℂ → Mat 3} (x : punctured P) (C : Realization V A)
    (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (ha : LogarithmicEnds P A) (hx : IsAlgebraic ℚ x.val) :
    ∃ T : Mat 3, T.det ≠ 0 ∧ ∀ σ g, let U := change T (conjugateRep x C σ hp ha g)
      U.transpose*U = 1 := by
  let z := of x.val x.property
  have h := V.polarized z z (V.covers z)
  let Q := (V.Q z).map (algebraMap ℚ ℂ)
  have hQ : Q.det ≠ 0 := by
    rw [show Q.det = ((V.Q z).det:ℂ) from ((algebraMap ℚ ℂ).map_det _).symm]
    exact_mod_cast h.nondegenerate
  have hS : Q.transpose = Q := by
    change (V.Q z).transpose.map (algebraMap ℚ ℂ) = Q
    rw [rank_three_symmetric h]
  obtain ⟨T,ht,he⟩ := exists_frame hQ hS
  exact ⟨T,ht,fun σ g => change_orthogonal ht he (monodromy_isometries z (conjugateRep_mem x C σ hp ha hx g)).2⟩

end
end ZilberPink.Fuchsian.FrickeSpin
