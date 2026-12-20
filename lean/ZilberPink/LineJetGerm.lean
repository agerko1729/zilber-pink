import ZilberPink.LineJetConjugate
import ZilberPink.LineJetConfiguration

/-! Joint tensor ratio tests give horizontal filtered Lie comparison germs. -/

namespace ZilberPink.Fuchsian.FilteredLine

open Coordinates Matrix Filter DiskFlow
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {a : Fin r → ℤ} {x : ℂ} {A B : Data r}

namespace LineJet

theorem upper_inverse {M : Mat r} (hM : M.det ≠ 0) (h : upper a M) : upper a M⁻¹ := by
  letI := M.invertibleOfIsUnitDet (isUnit_iff_ne_zero.mpr hM)
  exact blockTriangular_inv_of_blockTriangular
    (show M.BlockTriangular (fun i => OrderDual.toDual (a i)) from h)

theorem Flow.germ {F : Flow A x} {G : Flow B x} {M : Mat r}
    (hf : F.Flat) (hg : G.Flat) (hM : M.det ≠ 0) (hm : BracketMap M (bracket A x) (bracket B x))
    (hu : ∀ᶠ t in 𝓝 x, upper a (connect F.U G.U M t)) : Germ a A B x M := by
  refine ⟨connect F.U G.U M,connect G.U F.U M⁻¹,by simp [connect,F.initial,G.initial],?_⟩
  filter_upwards [F.equation,G.equation,hf,hg,hu] with t ht hs h₁ h₂ h₃
  let T := connect F.U G.U M t
  have hT : T.det ≠ 0 := by
    rw [show T = G.U t * M * (F.U t)⁻¹ from rfl,det_mul,det_mul]
    exact mul_ne_zero (mul_ne_zero hs.1 hM) ((F.U t).isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr ht.1)).ne_zero
  have he : connect G.U F.U M⁻¹ t = T⁻¹ := by
    simp only [T,connect,Matrix.mul_inv_rev,(F.U t).nonsing_inv_nonsing_inv (isUnit_iff_ne_zero.mpr ht.1),mul_assoc]
  have hb : BracketMap T (bracket A t) (bracket B t) := (h₂.mul hm).mul (h₁.inv ht.1)
  refine ⟨ht.connects hs _,hs.connects ht _,?_⟩
  rw [he]
  exact ⟨T.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hT),T.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hT),
    ⟨h₃,hb⟩,⟨upper_inverse hT h₃,hb.inv hT⟩⟩

variable {P : Finset ℂ}

theorem Flow.germ_of_move {F : Flow A x} {Q M : Mat r} (hf : F.Flat)
    (ha : RationalInParameter P A) (hp : ∀ p ∈ P, IsAlgebraic ℚ p) (hx : x ∉ P) (hq : IsAlgebraic ℚ x)
    (hQ : Q.det ≠ 0) (σ : ArithmeticAut) (hM : M.det ≠ 0)
    (h : ∀ t, OrbitDescent.LineMoves (F.configuration a Q t)
      (OrbitDescent.conjugate σ (F.configuration a Q t)) M) :
    ∃ d : ℂ, d ≠ 0 ∧ Germ a A (act A σ) x (d • M) := by
  obtain ⟨G⟩ := exists_flow (A := act A σ) (fun k => (ha k).conjugated hp σ) hx
  have he := F.ode σ G ha hp hx hq
  have hc : OrbitDescent.LineMoves (formTensor Q) (formTensor (Q.map σ)) M := h .form
  have ho : OrbitDescent.LineMoves (operationTensor A x Q) (operationTensor (act A σ) x (Q.map σ)) M := by
    rw [← operation_conjugate σ Q hq]
    exact h .operation
  obtain ⟨d,hd,hb⟩ := exists_bracket_scale hM hQ hc ho
  have hD : (d • M).det ≠ 0 := by rw [det_smul];exact mul_ne_zero (pow_ne_zero _ hd) hM
  have hu := F.upper_of_jets a G hM fun j l => by
    rw [← F.flagTensor_conjugate a G he j l]
    exact h (.flag j l)
  refine ⟨d,hd,Flow.germ hf (hf.acted σ G ha hp hx hq) hD hb ?_⟩
  filter_upwards [hu] with t ht i j hij
  rw [connect,Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_apply,← connect,ht i j hij,smul_zero]

end LineJet

open AffineLine

variable {P : Finset ℂ} {V : Variation (model P) r} {z : Space P}
    {D : V.MonodromySplit (smooth P) z} {b : Fin D.s → ℤ} {U : Data D.s}

theorem Presents.germ_of_jointRatios (h : Presents D b U) (hp : ∀ p ∈ P, IsAlgebraic ℚ p)
    (hx : x ∉ P) (hq : IsAlgebraic ℚ x) (hr : LineJet.JointRatios b U x) (σ : ArithmeticAut) :
    ∃ M, Germ b U (act U σ) x M := by
  obtain ⟨F,Q,hQ,ht⟩ := hr
  obtain ⟨M,hM,hm⟩ := LineJet.Flow.ratios_iff.mp ht σ
  obtain ⟨d,_,he⟩ := LineJet.Flow.germ_of_move (F.flat_of_presents h hx) h.1 hp hx hq hQ σ hM hm
  exact ⟨_,he⟩

end
end ZilberPink.Fuchsian.FilteredLine
