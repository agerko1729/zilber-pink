import ZilberPink.BBTExistLevel
import ZilberPink.BBTExistLine

/-!
# Algebraic period models of rank-two variations

In positive period dimension the full modular level suffices, with
an affine-line target. In period dimension zero one uses the point model.
-/

namespace ZilberPink.Coordinates.Variation

open Set Legendre DomainQuotient
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
    {M : ProjectiveModel X n} (V : Variation M 2) (hs : M.Smooth)
    (hp : 0 < V.data.p (whole X)) (z : X)

def rankTwoFactor : V.AlgebraicPeriodFactor hs (V.monodromy_le_modular_level hp z) JTarget := by
  let S := (V.exists_elliptic_change hp z).choose
  have hi : S.e.integral := (V.exists_elliptic_change hp z).choose_spec
  let I := S.identification (V.hodgeDomain_eq_univ_of_rank_two hs hp z) rfl (conjugate_modular_level hi)
  let E := I.homeo.trans (Modular.jLine rfl)
  have he (b) : Holomorphic univ b E :=
    S.pullback (E := I) (fun _ => rfl) (Modular.holomorphic_invariant _)
  refine V.linePeriodFactor hs _ (V.arithmetic_modular_level hs hp z).domain
    ((V.period_le_domain _).trans (V.domain_le_one_low_rank (by decide) _)) E he ?_
  intro k v t hv
  have h : Holomorphic univ ((Modular.jLine rfl).symm t) (v ∘ I.symm.homeo) :=
    S.reverse.pullback (E := I.symm) (fun _ => rfl) hv
  exact Modular.analytic_inverse rfl h

theorem exists_rank_two_factor :
    ∃ (Γ : Subgroup (RationalChange 2)) (hg : V.monodromyGroup z ≤ Γ),
      V.ArithmeticLevel hs z Γ ∧ (0 < V.data.p (whole X) → Γ = Modular.level) ∧
      ∃ (T : Type) (_ : TopologicalSpace T) (_ : IrreducibleSpace T) (m : ℕ) (N : ProjectiveModel T m)
        (F : V.AlgebraicPeriodFactor hs hg N), DenseRange F.f := by
  by_cases h : 0 < V.data.p (whole X)
  · let F := V.rankTwoFactor hs h z
    exact ⟨_,V.monodromy_le_modular_level h z,V.arithmetic_modular_level hs h z,fun _ => rfl,
      _,inferInstance,Subtype.irreducibleSpace F.reducedImage.isIrreducible,_,F.imageModel,
      F.restrictToImage,F.dense_restrictToImage⟩
  obtain ⟨Γ,hg,hl⟩ := V.exists_arithmeticLevel hs z
  obtain ⟨F,hF⟩ := V.exists_pointFactor hs hg hl.domain (le_antisymm (le_of_not_gt h) (Int.natCast_nonneg _))
  exact ⟨Γ,hg,hl,fun hp => (h hp).elim,_,inferInstance,inferInstance,_,_,F,hF⟩

end
end ZilberPink.Coordinates.Variation
