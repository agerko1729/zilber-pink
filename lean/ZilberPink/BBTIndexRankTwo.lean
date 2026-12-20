import ZilberPink.BBTIndexEmbedding
import ZilberPink.BBTIndexModular
import ZilberPink.AlgebraicZilberPink

/-!
# Reduced algebraic period models at every arithmetic level in ranks at most two

The prescribed group itself acts on the domain. A change of lattice
and orientation is used only to construct a finite modular projection.
-/

namespace ZilberPink.Coordinates

noncomputable section
namespace Variation
variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup z ≤ Γ) (hl : V.ArithmeticLevel hs z Γ)

include hl in
theorem exists_factor_of_rank_le_two (hr : r ≤ 2) :
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : IrreducibleSpace T) (m : ℕ) (N : ProjectiveModel T m)
      (F : V.AlgebraicPeriodFactor hs hg N), DenseRange F.f := by
  by_cases h : 0 < V.data.p (whole X)
  · have hh : r = 2 := by
      obtain ⟨i,j,hij⟩ := V.adjacent_of_positive_period h
      have hn : i.val ≠ j.val := by
        intro he
        rw [Fin.ext he] at hij
        omega
      omega
    subst r
    have ha := V.domain_le_one_low_rank (by decide) (whole X)
    have hp := V.period_le_domain (whole X)
    obtain ⟨B,hB⟩ := V.exists_rank_two_projection hs hg hl h
    exact V.exists_factor_of_projection hs hg hl.domain (by omega) B hB
  have hp : V.data.p (whole X) = 0 := le_antisymm (le_of_not_gt h) (Int.natCast_nonneg _)
  obtain ⟨F,hF⟩ := V.exists_pointFactor hs hg hl.domain hp
  exact ⟨_,inferInstance,inferInstance,_,_,F,hF⟩

end Variation

/-- Both the model existence and the finiteness assertion for every
dominant model, with the quantifiers of `AlgebraicZilberPink` in low rank. -/
theorem algebraicZilberPink_rank_le_two (B : ModelObj) {r : ℕ} (D : StalkVariation B.M r)
    (z : B.X) (Γ : Subgroup (RationalChange r)) (hg : D.atlas.monodromyGroup z ≤ Γ)
    (hl : D.atlas.ArithmeticLevel B.smooth z Γ) (hr : r ≤ 2) :
    (∃ (T : Type) (_ : TopologicalSpace T) (_ : IrreducibleSpace T) (m : ℕ)
      (N : ProjectiveModel T m) (F : D.atlas.AlgebraicPeriodFactor B.smooth hg N), DenseRange F.f) ∧
    ∀ (T : Type) [TopologicalSpace T] [IrreducibleSpace T] (m : ℕ)
      (N : ProjectiveModel T m) (F : D.atlas.AlgebraicPeriodFactor B.smooth hg N), DenseRange F.f →
      FiniteUnion (D.atlas.algebraicAtypical F.regular) := by
  refine ⟨D.atlas.exists_factor_of_rank_le_two B.smooth hg hl hr,?_⟩
  intro T _ _ m N F hd
  exact factoredZilberPink_small_or_full B D z Γ hg hl F hd (.inl (by omega))

end
end ZilberPink.Coordinates
