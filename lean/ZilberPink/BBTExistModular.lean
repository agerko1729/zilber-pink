import ZilberPink.BBTExistScalar
import ZilberPink.EllipticModularValues
import ZilberPink.BBTLegendreFactor
import ZilberPink.BBTSquareRestriction
import ZilberPink.BBTPoint

/-!
# An algebraic period factor for arbitrary half-plane systems

The map to the full modular quotient is regular in the coordinate j,
including around elliptic branch values. There is no choice of a
global Legendre parameter on the base.
-/

namespace ZilberPink.Coordinates.UpperCharts

open AffineLine Set Function Legendre
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} (U : UpperCharts M)

def modularMap (x : X) : Space ∅ := of (U.jValue x) (by simp)

variable [IrreducibleSpace X] (hs : M.Smooth)

include hs in
theorem regular_modularMap : M.RegularInCharts JTarget U.modularMap :=
  ProjectiveModel.regular_of_analytic_closed_fibers hs (U.analytic_jValue hs) (U.isClosed_jValue_fiber hs)

variable (ha : U.variation.data.a (whole X) = 1) (z : X)

/-- The full modular level and a regular map to the j-line. -/
def modularFactor : U.variation.AlgebraicPeriodFactor hs (U.monodromy_le_level z) JTarget := by
  have hD := U.hodgeDomain_eq_univ hs ha z
  let E := Modular.embed hD
  refine ⟨_,U.regular_modularMap hs,E,E.isClosedEmbedding,?_,?_⟩
  · intro x
    apply Modular.injective_invariant
    exact (Modular.invariant_embed hD _).trans (U.period_jValue hs z x).symm
  intro t
  have hl := U.arithmetic_level hs ha z
  obtain ⟨k,⟨L⟩⟩ := U.variation.exists_domainEmbeddingChart hs (U.monodromy_le_level z) hl.domain
    (E (JTarget.point t))
  obtain ⟨g,b,hg,hb,h⟩ := Modular.analytic_extensions hD t L
  exact ⟨0,k,L,g,b,one_ne_zero,hg,hb,h⟩

@[simp] theorem modularFactor_f : (U.modularFactor hs ha z).f = U.modularMap := rfl

theorem exists_modular_factor :
    ∃ (Γ : Subgroup (RationalChange 2)) (hg : U.variation.monodromyGroup z ≤ Γ),
      U.variation.ArithmeticLevel hs z Γ ∧ (U.variation.data.a (whole X) = 1 → Γ = Modular.level) ∧
      ∃ (T : Type) (_ : TopologicalSpace T) (_ : IrreducibleSpace T) (m : ℕ) (N : ProjectiveModel T m)
        (F : U.variation.AlgebraicPeriodFactor hs hg N), DenseRange F.f := by
  let V := U.variation
  by_cases h : V.data.a (whole X) = 1
  · let F := U.modularFactor hs h z
    exact ⟨_,U.monodromy_le_level z,U.arithmetic_level hs h z,fun _ => rfl,_,inferInstance,
      Subtype.irreducibleSpace F.reducedImage.isIrreducible,_,F.imageModel,F.restrictToImage,F.dense_restrictToImage⟩
  have hp : V.data.p (whole X) = 0 := by
    have hd := V.domain_le_one_low_rank (by decide) (whole X)
    have hh := V.period_le_domain (whole X)
    have hn : 0 ≤ V.data.p (whole X) := Int.natCast_nonneg _
    omega
  obtain ⟨Γ,hg,hl⟩ := V.exists_arithmeticLevel hs z
  obtain ⟨F,hF⟩ := V.exists_pointFactor hs hg hl.domain hp
  exact ⟨Γ,hg,hl,fun ha => (h ha).elim,_,inferInstance,inferInstance,_,_,F,hF⟩

end
end ZilberPink.Coordinates.UpperCharts
