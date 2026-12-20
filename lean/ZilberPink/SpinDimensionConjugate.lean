import ZilberPink.SpinDimensionEquiv

/-! The ternary-ideal condition depends only on the Lie algebra up to rational conjugation. -/

namespace ZilberPink.Fuchsian.SpinSquare.Dimension

open Matrix Module Coordinates Set Function
noncomputable section

variable {A B : ModelObj} {r : ℕ} {V : Variation A.M r} {W : Variation B.M r} {x : A.X} {y : B.X}
    {D : V.MonodromySplit A.smooth x} {E : W.MonodromySplit B.smooth y}

private theorem matrix_conjugate {t : ℕ} (I : IntegralEmbedding (r*r) t) (σ : ℂ ≃+* ℂ) (v : Vec t) :
    I.asMatrix ℂ (σ ∘ v) = (I.asMatrix ℂ v).map σ := by
  ext i j
  change (∑ k, (I.entry (Segre.index i j) k : ℂ) * σ (v k)) =
    σ (∑ k, (I.entry (Segre.index i j) k : ℂ) * v k)
  simp only [map_sum,map_mul,map_intCast]

private theorem act_conjugate (T : RationalChange r) (σ : ℂ ≃+* ℂ) (X : Mat r) :
    T.act (X.map σ) = (T.act X).map σ := by
  have he (T : RationalChange r) : T.l.map σ = T.l := by
    ext i j
    change σ (T.l i j) = T.l i j
    obtain ⟨a,ha⟩ := T.l_rat i j
    rw [←ha,map_ratCast]
  have hv : T.v.map σ = T.v := he T.reverse
  rw [RationalChange.act,RationalChange.act,Matrix.map_mul,Matrix.map_mul,he,hv]

private def lieConjugate (T : RationalChange r) {L K : LieSubalgebra ℂ (Mat r)}
    (hf : MapsTo T.act L K) (hg : MapsTo T.reverse.act K L) : L ≃ₗ⁅ℂ⁆ K where
  toFun X := ⟨T.act X.1,hf X.2⟩
  invFun X := ⟨T.reverse.act X.1,hg X.2⟩
  left_inv X := Subtype.ext (T.reverse_act X.val)
  right_inv X := Subtype.ext (T.act_reverse X.val)
  map_add' X Y := Subtype.ext ((sandwich T.l T.v).map_add X.val Y.val)
  map_smul' c X := Subtype.ext ((sandwich T.l T.v).map_smul c X.val)
  map_lie' := by
    intro X Y
    apply Subtype.ext
    change T.act (X.val * Y.val - Y.val * X.val) = T.act X.val * T.act Y.val - T.act Y.val * T.act X.val
    rw [←T.act_mul,←T.act_mul]
    exact (sandwich T.l T.v).map_sub _ _

theorem TernaryIdeals.of_conjugate (h : TernaryIdeals D) (T : RationalChange r)
    (hf : MapsTo T.act (lie (V.algebraicMonodromy x)) (lie (W.algebraicMonodromy y)))
    (hg : MapsTo T.reverse.act (lie (W.algebraicMonodromy y)) (lie (V.algebraicMonodromy x))) :
    TernaryIdeals E := by
  have hf' : MapsTo T.act (D.movingLie ℂ) (E.movingLie ℂ) := by
    rw [D.movingLie_complex,E.movingLie_complex]
    exact hf
  have hg' : MapsTo T.reverse.act (E.movingLie ℂ) (D.movingLie ℂ) := by
    rw [E.movingLie_complex,D.movingLie_complex]
    exact hg
  let e := lieConjugate T hf' hg'
  have he (v : Vec D.s) : E.E.asMatrix ℂ (coordMap e v) = T.act (D.E.asMatrix ℂ v) :=
    congrArg Subtype.val (coordMap_eq e v)
  refine h.of_equiv e fun σ v => (E.E.left_asMatrix ℂ).injective ?_
  rw [he,matrix_conjugate,matrix_conjugate,he,act_conjugate]

end
end ZilberPink.Fuchsian.SpinSquare.Dimension
