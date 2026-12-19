import ZilberPink.AAMFixed
import ZilberPink.AAITraceOrbit
import ZilberPink.AAHDyadic

/-!
# Fixed-group rectangles and the original matrix trace orbit

The geometric Hodge realization supplies the word basis,
the nonzero Gram determinant and integer coefficients.
An action on the profinite completion remains an input.
-/

namespace ZilberPink.Trace.Markings

open Set Arithmetic

variable {W H D T Γ : Type} [Group W] [Group Γ] [Fintype D] [DecidableEq D] [Fintype H] [Fintype T]
    {r : ℕ} (ρ : W →* Matrix (Fin r) (Fin r) ℤ)
    (P : Markings W (Completion W) H D T Γ) (x : P.State) (hι : P.ι = eta W)
    (hd : (gram (P.ordinary x) P.w P.b).det ≠ 0)
    (he : ∀ a, coefficient (P.ordinary x) P.e a = ((ρ a).trace : ℤ_[2]))

include hι hd he

theorem kernelRectangles_iff_matrixOrbit :
    P.KernelRectangles x ↔ (traceOrbit P.α (matrixTrace (dyadic ρ))).Finite := by
  rw [P.kernelRectangles_iff_finite x hd (fun a _ => ⟨_,he a⟩),
    coefficient_eq_dyadicCharacter ρ P x hι he,finite_matrixOrbit_iff]

theorem matrixOrbit_finite_iff_fixed :
    (traceOrbit P.α (matrixTrace (dyadic ρ))).Finite ↔ ∀ g : P.kernel, g • x = x := by
  rw [finite_matrixOrbit_iff,← coefficient_eq_dyadicCharacter ρ P x hι he]
  exact P.finite_orbit_iff_fixed x hd (fun a _ => ⟨_,he a⟩)

end ZilberPink.Trace.Markings

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Set Arithmetic Trace Module

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {z : X} {hs : M.Smooth} (D : V.SquareSpan z hs)
    (B : Basis (Fin D.s) ℤ (V.loopOrder z)) {i : Fin D.s} (hi : B i = 1)
    {H Γ : Type} [Group Γ] [Fintype H]

include hi in
theorem exists_rectangle_criterion (u : H → FundamentalGroup M.Points (M.point z))
    (hu : Subgroup.closure (range u) = ⊤)
    (α : Γ →* MulAut (Completion (FundamentalGroup M.Points (M.point z)))) (hα : ∀ g, Continuous (α g)) :
    let F := FundamentalGroup M.Points (M.point z)
    let ρ := V.integerPiMatrices z
    ∃ (T : Finset F) (P : Markings F (Completion F) H (Fin D.s) T Γ)
      (x : P.State), P.ι = eta F ∧ P.u = u ∧ P.α = α ∧ P.e = i ∧
      P.ordinary x = reduce (Int.castRingHom ℤ_[2]) (D.orderPointed B) ∧
      (Trace.gram (P.ordinary x) P.w P.b).det ≠ 0 ∧
      coefficient x.full i = dyadicCharacter ρ ∧
      (P.KernelRectangles x ↔ (traceOrbit α (matrixTrace (dyadic ρ))).Finite) ∧
      ((traceOrbit α (matrixTrace (dyadic ρ))).Finite ↔ ∀ g : P.kernel, g • x = x) := by
  obtain ⟨T,b,P,x,hι,hP,hg,he,_,_,_,hx,hd,h⟩ := D.exists_order_markings B hi u hu α hα
  have hc : ∀ a, coefficient (P.ordinary x) P.e a = ((V.integerPiMatrices z a).trace : ℤ_[2]) := by rwa [he]
  refine ⟨T,P,x,hι,hP,hg,he,hx,hd,?_,?_,?_⟩
  · rw [← he]
    exact Markings.coefficient_eq_dyadicCharacter _ P x hι hc
  · rw [← hg]
    exact Markings.kernelRectangles_iff_matrixOrbit _ P x hι hd hc
  · rw [← hg]
    exact Markings.matrixOrbit_finite_iff_fixed _ P x hι hd hc

end ZilberPink.Coordinates.Variation.SquareSpan
