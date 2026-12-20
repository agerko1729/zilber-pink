import ZilberPink.AAXLog

/-!
# A square root respects intertwiners uniformly near the identity
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FormCorrection

open Matrix
variable {r : ℕ} {A B D Q U X Y : Mat r}

/-- A variant of the Sylvester estimate from AAXSquare. -/
theorem intertwines (h : ‖1-A‖ + ‖1-B‖ < 2) (hD : (A*A)*D = D*(B*B)) : A*D = D*B := by
  let C := A*D-D*B
  have hc : A*C + C*B = 0 := by
    simp only [C,mul_sub,sub_mul,← mul_assoc,hD]
    abel
  have he : (2:ℂ) • C = (1-A)*C + C*(1-B) := by
    rw [two_smul,sub_mul 1 A C,mul_sub C 1 B,one_mul,mul_one,sub_add_sub_comm C (A*C) C (C*B),hc,sub_zero]
  have hz : 2 * ‖C‖ ≤ (‖1-A‖ + ‖1-B‖) * ‖C‖ := by
    calc
      _ = ‖(2:ℂ) • C‖ := by rw [norm_smul]; norm_num
      _ = ‖(1-A)*C + C*(1-B)‖ := congrArg norm he
      _ ≤ ‖(1-A)*C‖ + ‖C*(1-B)‖ := norm_add_le _ _
      _ ≤ ‖1-A‖ * ‖C‖ + ‖C‖ * ‖1-B‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
      _ = _ := by ring
  by_contra hn
  exact (mul_lt_mul_of_pos_right h (norm_pos_iff.mpr (sub_ne_zero.mpr hn))).not_ge hz

theorem square_root (r : ℕ) :
    ∃ T : Mat r → Mat r, ContinuousAt T 1 ∧ T 1 = 1 ∧ ∀ᶠ X in 𝓝 1,
      T X*T X = X ∧ (∀ Y, X*Y = Y*X → T X*Y = Y*T X) ∧
        ∀ Q, X.transpose*Q = Q*X → (T X).transpose*Q = Q*T X := by
  obtain ⟨K,hK,h₀,_,he⟩ := Tensor.exists_log_of_formats r ∅
  let T := fun X => NormedSpace.exp ((1/2:ℂ) • K X)
  have hK' : ContinuousAt (fun X => (1/2:ℂ) • K X) 1 := continuousAt_const.smul hK.continuousAt
  have ht : ContinuousAt T 1 := (show AnalyticAt ℂ NormedSpace.exp ((1/2:ℂ) • K 1) from NormedSpace.exp_analytic _).continuousAt.comp_of_eq hK' rfl
  have h₁ : T 1 = 1 := by simp only [T,h₀,smul_zero,NormedSpace.exp_zero]
  have hs : ∀ᶠ X in 𝓝 (1 : Mat r), ‖1-X‖ < 1 ∧ ‖1-X.transpose‖ < 1 := by
    have ha : Continuous (fun X : Mat r => ‖1-X‖) := by fun_prop
    have hb : Continuous (fun X : Mat r => ‖1-X.transpose‖) := by fun_prop
    exact (ha.continuousAt.eventually_lt continuousAt_const (by simp)).and
      (hb.continuousAt.eventually_lt continuousAt_const (by simp))
  have hh := ht.tendsto
  rw [h₁] at hh
  refine ⟨T,ht,h₁,?_⟩
  filter_upwards [he,hh.eventually hs] with X he hs
  have hd : T X*T X = X := by
    unfold T
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _),← add_smul,
      show (1/2:ℂ)+1/2 = 1 by norm_num,one_smul,he.1]
  refine ⟨hd,fun Y hY => intertwines (by linarith only [hs.1]) (by rw [hd,hY]),?_⟩
  intro Q hQ
  apply intertwines (by linarith only [hs.1,hs.2])
  rw [← transpose_mul,hd,hQ]

end FormCorrection
end
end ZilberPink.Fuchsian
