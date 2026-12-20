import ZilberPink.LineJetConfiguration
import ZilberPink.LineJetReverse

/-! Joint ratios are intrinsic under isomorphisms of filtered connection
germs carrying the bracket, provided the auxiliary matrix moves with the frame. -/

namespace ZilberPink.Fuchsian.FilteredLine.LineJet

open Coordinates Matrix Filter DiskFlow
open scoped Topology Matrix Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {a : Fin r → ℤ} {x : ℂ} {A B : Data r} {M Q : Mat r}

theorem form_moves (M Q : Mat r) :
    OrbitDescent.LineMoves (formTensor Q) (formTensor (M*(Q*Mᵀ))) M := by
  refine ⟨1,one_ne_zero,?_⟩
  rw [one_smul]
  funext i v
  cases i
  have hv : v = ![v 0,v 1] := by funext k; fin_cases k <;> rfl
  rw [hv,form_action]
  rfl

theorem operation_moves (h : BracketMap M (bracket A x) (bracket B x)) (Q : Mat r) :
    OrbitDescent.LineMoves (operationTensor A x Q) (operationTensor B x (M*(Q*Mᵀ))) M := by
  refine ⟨1,one_ne_zero,?_⟩
  rw [one_smul]
  funext i v
  cases i
  have hv : v = ![v 0,v 1,v 2] := by funext k; fin_cases k <;> rfl
  rw [hv,operation_action,h]
  rfl

variable (F : Flow A x) (G : Flow B x)

theorem Flow.moves_of_germ (h : Germ a A B x M) (Q : Mat r) :
    M.det ≠ 0 ∧ ∀ t, OrbitDescent.LineMoves (F.configuration a Q t) (G.configuration a (M*(Q*Mᵀ)) t) M := by
  obtain ⟨C,D,rfl,h⟩ := h
  have ha := h.self_of_nhds.2.2
  have hd := det_ne_zero_of_right_inverse ha.right
  refine ⟨hd,?_⟩
  have he := connected_germ F.equation G.equation (h.mono fun _ ht => ht.1)
  rw [F.initial,G.initial,inv_one,mul_one,one_mul] at he
  have hk : ∀ᶠ t in 𝓝 x, upper a (connect F.U G.U (C x) t) := by
    filter_upwards [he,h] with t ht hc
    rw [← ht]
    exact hc.2.2.forward.1
  rintro (_|_|⟨j,l⟩)
  · exact form_moves (C x) Q
  · exact operation_moves ha.forward.2 Q
  exact F.jets_of_upper a G hd hk j l

theorem Flow.ratios_of_germ (h : Germ a A B x M) (hr : F.Ratios a Q) :
    G.Ratios a (M*(Q*Mᵀ)) := by
  obtain ⟨hd,hh⟩ := F.moves_of_germ G h Q
  apply Flow.ratios_iff.mpr
  intro σ
  obtain ⟨N,hn,hN⟩ := Flow.ratios_iff.mp hr σ
  refine ⟨M.map σ * (N*M⁻¹),?_,fun t => (((hh t).symm hd).trans (hN t)).trans ((hh t).map σ)⟩
  rw [det_mul,det_mul]
  exact mul_ne_zero (OrbitDescent.map_det_ne_zero σ hd)
    (mul_ne_zero hn (M.isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr hd)).ne_zero)

theorem JointRatios.of_germ (hr : JointRatios a A x) (h : Germ a A B x M) (G : Flow B x) :
    JointRatios a B x := by
  obtain ⟨F,Q,hQ,ht⟩ := hr
  have hd := (F.moves_of_germ G h Q).1
  refine ⟨G,_,?_,F.ratios_of_germ G h ht⟩
  rw [det_mul,det_mul,det_transpose]
  exact mul_ne_zero hd (mul_ne_zero hQ hd)

end
end ZilberPink.Fuchsian.FilteredLine.LineJet
