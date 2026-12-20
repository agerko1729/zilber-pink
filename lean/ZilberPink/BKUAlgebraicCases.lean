import ZilberPink.BKUCases
import ZilberPink.BBTIndexRankTwo

/-!
# Algebraic integral Zilber–Pink at every arithmetic level in lattice rank at most two
-/

namespace ZilberPink.Coordinates.BKU

open Function Set Filter
open scoped Topology
noncomputable section

open DomainQuotient

variable (B : ModelObj) {r : ℕ} (D : StalkVariation B.M r) (z : B.X) (Γ : Subgroup (RationalChange r))
    (hg : D.atlas.monodromyGroup z ≤ Γ) (hl : D.atlas.ArithmeticLevel B.smooth z Γ)

theorem analytic_empty (h : r ≤ 3 ∨ D.atlas.data.p (whole B.X) = 0 ∨ D.atlas.data.a (whole B.X) ≤ 1) :
    D.atlas.atypicalBySheaf B.smooth hg hl.domain = ∅ := by
  rw [D.atlas.atypicalBySheaf_eq,D.atlas.atypicalByDimension_eq B.smooth hg hl.domain]
  exact (D.atlas.domainConclusion_of_small B.smooth hg hl.domain h).2.1

include hl in
theorem proper_empty (hp : IsProperMap (D.atlas.hodgePeriodMap hg B.smooth))
    (h : r ≤ 3 ∨ D.atlas.data.p (whole B.X) = 0 ∨ D.atlas.data.a (whole B.X) ≤ 1) :
    atypical D.atlas hg = ∅ := by
  rw [atypical_eq D.atlas hg B.smooth hl.domain hp,analytic_empty B D z Γ hg hl h]

include hl in
theorem algebraic_empty {T : Type} [TopologicalSpace T] [IrreducibleSpace T] {m : ℕ}
    {N : ProjectiveModel T m} (F : D.atlas.AlgebraicPeriodFactor B.smooth hg N) (hd : DenseRange F.f)
    (h : r ≤ 3 ∨ D.atlas.data.p (whole B.X) = 0 ∨ D.atlas.data.a (whole B.X) ≤ 1) :
    D.atlas.algebraicAtypical F.regular = ∅ := by
  rw [← F.atypical_eq hl.domain hd,analytic_empty B D z Γ hg hl h]

include hl in
/-- No properness, supplied factorization or generic-group containment
is required. The rank condition is on the integral lattice. -/
theorem rank_le_two (hr : r ≤ 2) :
    LocusAtLevel B D z Γ hg ∧
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : IrreducibleSpace T) (m : ℕ)
      (N : ProjectiveModel T m) (F : D.atlas.AlgebraicPeriodFactor B.smooth hg N),
        DenseRange F.f ∧ D.atlas.algebraicAtypical F.regular = ∅ := by
  obtain ⟨⟨T,i,j,m,N,F,hd⟩,hf⟩ := algebraicZilberPink_rank_le_two B D z Γ hg hl hr
  letI := i
  letI := j
  exact ⟨locusAtLevel_of_finite (B:=B) (D:=D) F hd (hf T m N F hd),
    T,i,j,m,N,F,hd,algebraic_empty B D z Γ hg hl F hd (.inl (by omega))⟩

end
end ZilberPink.Coordinates.BKU
