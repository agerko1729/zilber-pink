import ZilberPink.SpinProductFull

/-! Passing to the moving adjoint preserves the rational Lie-ideal condition. -/

namespace ZilberPink.Coordinates.SpinProduct

open Fuchsian.SpinSquare.Dimension Fuchsian.SpinSquare.Product Set WeightedVariation
noncomputable section

variable {A B : ModelObj} {r s : ℕ} {V : Variation A.M r} {W : Variation B.M s}

variable {x : A.X} {D : V.MonodromySplit A.smooth x}
    (E : D.moving.variation.MonodromySplit A.smooth x)

theorem moving_ternary (h : TernaryIdeals D) : TernaryIdeals E := by
  let g := D.adjointEquiv E ℂ
  let e := (D.movingLieEquiv ℂ).symm.trans (g.trans (E.movingLieEquiv ℂ))
  have he (v : Vec D.s) : e (D.movingLieEquiv ℂ v) = E.movingLieEquiv ℂ (g v) := by
    simp only [e,LinearEquiv.trans_apply,LinearEquiv.symm_apply_apply]
  have hb (X Y : D.movingLie ℂ) : e ⁅X,Y⁆ = ⁅e X,e Y⁆ := by
    obtain ⟨v,rfl⟩ := (D.movingLieEquiv ℂ).surjective X
    obtain ⟨w,rfl⟩ := (D.movingLieEquiv ℂ).surjective Y
    rw [←D.movingLieEquiv_br,he,he,he]
    apply Subtype.ext
    change E.E.asMatrix ℂ (g (D.E.br ℂ v w)) =
      E.E.asMatrix ℂ (g v) * E.E.asMatrix ℂ (g w) - E.E.asMatrix ℂ (g w) * E.E.asMatrix ℂ (g v)
    simp only [g,D.adjointEquiv_apply]
    exact D.E.adjoint_br ℂ D.moving_br_matrix v w
  let f : D.movingLie ℂ →ₗ⁅ℂ⁆ E.movingLie ℂ := { toLinearMap := e.toLinearMap, map_lie' := hb _ _ }
  let T := LieEquiv.ofBijective f e.bijective
  have ht (v : Vec D.s) : coordMap T v = g v :=
    (E.movingLieEquiv ℂ).injective ((coordMap_eq T v).trans (he v))
  apply h.of_equiv T
  intro σ v
  rw [ht,ht]
  funext i
  change (∑ j, (D.adjointChange E i j : ℂ) * σ (v j)) =
    σ (∑ j, (D.adjointChange E i j : ℂ) * v j)
  simp only [map_sum,map_mul,map_intCast]

theorem full_moving (h : TernaryIdeals D) : FullTernary D.moving.variation := by
  obtain ⟨E⟩ := D.moving.variation.exists_monodromySplit_smooth A.smooth x
  exact ⟨x,E,moving_ternary E h,D.fullLie⟩

end
end ZilberPink.Coordinates.SpinProduct
