import ZilberPink.AndreFactored

/-!
# The ordered product factor on full-domain pullbacks of the Legendre pair
-/

namespace ZilberPink.Legendre.PeriodSquare

open Set Coordinates AffineLine
noncomputable section

variable {S : ModelObj} {f : S.X → Plane} (hf : S.M.RegularInCharts M f)

theorem ordered_factor_pullback (ha : (pair.pullback hf).data.a (whole S.X) = 2) (z : S.X) :
    ∃ (hΓ : (pair.pullback hf).monodromyGroup z ≤ ModularSquare.level)
      (F : (pair.pullback hf).AlgebraicPeriodFactor S.smooth hΓ ModularSquare.Target),
      (pair.pullback hf).ArithmeticLevel S.smooth z ModularSquare.level ∧
      (∀ x, F.f x = ModularSquare.into ![jInvariant (coord (f x).fst),jInvariant (coord (f x).snd)]) ∧
      DenseRange F.restrictToImage.f ∧ FiniteUnion F.imageAtypical := by
  let P := parameter ((L.regular_fst L).comp hf)
  let Q := parameter ((L.regular_snd L).comp hf)
  have he : pair.pullback hf = ModularSquare.system P Q := rfl
  rw [he] at ha ⊢
  have hp : S.M.RegularInCharts L P.toLine := (L.regular_fst L).comp hf
  have hq : S.M.RegularInCharts L Q.toLine := (L.regular_snd L).comp hf
  let F := ModularSquare.regularFactor P Q hp hq ha z
  have hh := ModularSquare.regularFactor_conclusion P Q hp hq ha z
  exact ⟨ModularSquare.monodromy_le_level P Q z,F,hh.1,fun _ => rfl,hh.2⟩

end
end ZilberPink.Legendre.PeriodSquare
