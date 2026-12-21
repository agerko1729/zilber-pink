import ZilberPink.BKUDualLine

/-! A common nonzero equation implies finiteness of the dominant drops. -/

namespace ZilberPink.Coordinates.Variation
open AffineLine PlaneVariation Set Filter
open scoped Topology
noncomputable section

variable {P Q : Finset ℂ} {r s : ℕ} (V : Variation (model P) r) (W : Variation (model Q) s)
    (hw : W.weight = V.weight) {x : Space P} {y : Space Q}
    (D : V.MonodromySplit (smooth P) x) (E : W.MonodromySplit (smooth Q) y)

theorem dual_finite_of_equation
    (hv : NoProperRationalIdeal (lieSpace (V.rational_algebraicMonodromy x)))
    (hw' : NoProperRationalIdeal (lieSpace (W.rational_algebraicMonodromy y)))
    (q : MvPolynomial (Fin 2) ℂ) (hq : q ≠ 0)
    (he : ∀ (u : Space P) (v : Space Q) (g : ℂ → ℂ) (T : Vec D.s ≃ₗ[ℂ] Vec E.s),
      AnalyticAt ℂ g (coord v) → g (coord v) = coord u → deriv g (coord v) ≠ 0 →
      (∀ᶠ t in 𝓝 (coord v), ∀ p : ℤ,
        T '' step D.moving.variation.label (D.moving.variation.H u (line P (g t))) p =
        step E.moving.variation.label (E.moving.variation.H v (line Q t)) p) →
      MvPolynomial.eval ![coord u,coord v] q = 0) :
    {Y : Subvariety ((model P).Product (model Q)) |
      ((model P).regular_fst (model Q)).imageClosure Y = whole (Space P) ∧
      ((model P).regular_snd (model Q)).imageClosure Y = whole (Space Q) ∧
      (V.productSum W hw).data.a Y < (V.productSum W hw).data.a (whole _)}.Finite := by
  refine (DualLie.finite_dominating_zeros P Q hq).subset ?_
  rintro Y ⟨h₁,h₂,hr⟩
  refine ⟨?_,h₁⟩
  by_contra hn
  obtain ⟨u,v,g,T,hne,ha,h₀,hd,hT⟩ := V.dual_line W hw D E hv hw' h₁ h₂ hr q (not_subset.mp hn)
  exact hne (he u v g T ha h₀ hd hT)

end
end ZilberPink.Coordinates.Variation
