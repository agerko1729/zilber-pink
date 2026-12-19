import ZilberPink.PeriodExcessOptima

/-!
# Equivalence of Zilber–Pink with universal numerical non-density
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

/-- A Zariski non-density assertion. There is no period quotient or
singularity clause, and no bound on the number of components. -/
def NumericalNonDensity : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (V : Variation B.M r), closure (locus V.data.numerical) ≠ univ

theorem NumericalNonDensity.finiteOptima (h : NumericalNonDensity)
    (B : ModelObj) {r : ℕ} (V : Variation B.M r) : V.FiniteOptima := by
  apply V.finiteOptima_of_nondense_pieces
  intro Y
  obtain ⟨S⟩ := B.exists_smoothPiece Y
  exact ⟨S,h S.B _ _⟩

/-- Finiteness of the union at one domain level gives numerical
non-density on this base. It need not give optimal finiteness
inside every closed subset of this base. -/
theorem Variation.nondense_of_combined {B : ModelObj} {r : ℕ} (V : Variation B.M r)
    {z : B.X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
    (hl : V.DomainLevel B.smooth z Γ) (h : FiniteUnion (V.chosenCombined hΓ (V.hodgeSingular hΓ))) :
    closure (locus V.data.numerical) ≠ univ := by
  let S := V.chosenCombined hΓ (V.hodgeSingular hΓ)
  have hf : FiniteLocus S := finiteLocus_of_finite_max B.smooth.1 _ h.finite_maximal
  have he : V.chosenImageNumerical hΓ = V.data.numerical := by
    rw [V.chosenImageNumerical_eq,V.imageNumerical_eq_smooth B.smooth]
  have hn : whole B.X ∉ S := by
    rintro (hh | ⟨_,hh⟩)
    · rw [he] at hh
      exact lt_irrefl _ hh.2
    apply V.singular_preimage_proper B.smooth hΓ hl
    exact eq_univ_of_forall fun x => hh ⟨x,mem_univ _,rfl⟩
  have hs : locus V.data.numerical ⊆ locus S := by
    intro x hx
    obtain ⟨Y,hY,hy⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨Y,Or.inl (he.symm ▸ hY),hy⟩
  exact fun ha => hf.ne_univ hn (eq_univ_of_subset (closure_minimal hs hf.2.2) ha)

theorem AtypicalLocusConjecture.nondense (h : AtypicalLocusConjecture) : NumericalNonDensity := by
  intro B r V
  obtain ⟨z⟩ := (inferInstance : Nonempty B.X)
  obtain ⟨Γ,hΓ,hl⟩ := V.exists_arithmeticLevel B.smooth z
  exact V.nondense_of_combined hΓ hl.domain (h B.X _ B.M B.smooth r V z Γ hΓ hl)

theorem NumericalNonDensity.domainFiniteness (h : NumericalNonDensity) : DomainFiniteness :=
  domainFiniteness_of_optima (fun B _ V => h.finiteOptima B V)

/-- Both sides quantify over *all* variations. The forward implication
uses the properness of the singular inverse image. The reverse one uses
non-density again on smooth pieces of subvarieties. -/
theorem zilberPink_iff_numerical_nondensity : ZilberPinkConjecture ↔ NumericalNonDensity :=
  ⟨fun h => (zilberPink_iff_atypicalLocus.mp h).nondense,
    fun h => zilberPink_iff_atypicalLocus.mpr h.domainFiniteness.arithmetic.atypicalLocus⟩
end
end ZilberPink.Coordinates
