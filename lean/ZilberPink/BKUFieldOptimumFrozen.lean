import ZilberPink.BKUFieldOptimum
import ZilberPink.BKUFrozenExample

/-!
# A projector crossing with orbit gap exactly two

The frozen reciprocal system has arithmetic patches everywhere
and finitely many complex optima on each closed input.
-/

namespace ZilberPink.Legendre.Reciprocal

open Coordinates Set
noncomputable section

theorem fixed_factor_projector_failure :
    ∃ W : WeightedVariation base.M 0, W.r = 12 ∧ W.V.data.p (whole Line) = 1 ∧
      W.V.data.a (whole Line) = 4 ∧ W.V.FiniteOptima ∧ W.V.HasArithmeticCharts univ ∧
      (optima W.V.data.e (base.M.arithmeticInside univ)).Finite ∧
      ∃ x : Line, W.V.pointOrbitRank x = 2 ∧ point x ∈ optima W.V.data.e (inside univ) ∧
        ¬ Chow.DefinedOverAlgebraics base.M.chow {x} ∧ stable.envelope (point x) = whole Line ∧
        (∃ (s : ℕ) (L : base.M.ImmersedPlot (whole Line) x s),
          Nonempty (W.V.ArithmeticPatch L) ∧ Nonempty (ProjectiveModel.FieldProjection stable L)) ∧
        ∀ s (L : base.M.ImmersedPlot (whole Line) x s) (D : W.V.ArithmeticPatch L)
          (P : ProjectiveModel.FieldProjection stable L),
          ¬ D.projectorPatch.ShortSlots P (W.V.gradingVector x) ∧
          D.projectorPatch.LinearFailure P (W.V.gradingVector x) := by
  obtain ⟨W,hr,hp,ha,hf,_,hc,_,hfin,_,_,_,_,_,x,hx,hz,hn,_⟩ := fixed_factor_obstruction
  obtain ⟨y,hy,_,_,_,hh⟩ :=
    W.V.exists_optimum_projector_failure (B:=base) stable base.M.definedOverAlgebraics_univ hz hn
  change y = x at hy
  subst y
  have he : stable.envelope (point x) = whole Line := by
    by_contra hne
    obtain ⟨z,he⟩ := eq_point_of_lt_curve base.smooth.1 (AffineLine.sdim_whole poles).le hne
    have ht := stable.le_envelope (point x) (mem_singleton x)
    rw [he] at ht
    change x = z at ht
    subst z
    exact hn ((stable.envelope_eq_iff (point x)).mp he)
  obtain ⟨s,L,hD⟩ := hc x (mem_univ x)
  exact ⟨W,hr,hp,ha,hf,hc,hfin,x,hx,hz,hn,he,⟨s,L,hD,stable.exists_fieldProjection L⟩,hh⟩

end
end ZilberPink.Legendre.Reciprocal
