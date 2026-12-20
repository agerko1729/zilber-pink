import ZilberPink.ComparisonAdjointPointwise
import ZilberPink.EllipticModularConclusion
import ZilberPink.AAJRank

/-!
# Finiteness from representations on a nonmeagre set

Orbit ranks of the full generic adjoint agree with the
original ones. The local quotient therefore controls the
defect increments, including on singular subvarieties.
-/

namespace ZilberPink.Coordinates.Variation

open Set EndHodge
noncomputable section

variable {S : ModelObj} {r s l : ℕ} {V : Variation S.M r} {W : Variation S.M s}
    {z : S.X} {F : IntegralEmbedding (s*s) l}

theorem generic_end_quotient_of_nonmeagre (h : ¬ IsMeagre (S.M.value ⁻¹' {x | V.RepresentsAt W x}))
    (B : (W.based S.smooth z).endomorphisms.Subsystem F) (hb : F.space = lieSubspace (W.rational_genericGroup S.smooth z)) :
    V.endomorphisms.LocalHodgeQuotient B.variation := by
  obtain ⟨_,_,ha,⟨A⟩⟩ := V.exists_adjointSubsystem S.smooth z
  exact (V.endSubsystem_subobject S.smooth z A).quotient.trans (adjoint_quotient_of_nonmeagre h A B ha hb)

theorem optima_subset_of_nonmeagre_representations (h : ¬ IsMeagre (S.M.value ⁻¹' {x | V.RepresentsAt W x}))
    (A : Set (Subvariety S.X)) : optima W.data.e A ⊆ optima V.data.e A := by
  obtain ⟨z⟩ := (inferInstance : Nonempty S.X)
  obtain ⟨_,_,hb,⟨B⟩⟩ := W.exists_adjointSubsystem S.smooth z
  have he : B.variation.data.e = W.data.e := funext fun Y =>
    congrArg (· - sdim Y) (congrFun (B.generic_orbit hb) Y)
  rw [← he]
  exact (V.representation_endomorphisms.trans (generic_end_quotient_of_nonmeagre h B hb).representation).optima_subset
    S.smooth A

theorem finiteOptima_of_nonmeagre_representations (h : ¬ IsMeagre (S.M.value ⁻¹' {x | V.RepresentsAt W x}))
    (hv : V.FiniteOptima) : W.FiniteOptima :=
  fun A hA => (hv A hA).subset (optima_subset_of_nonmeagre_representations h (inside A))

theorem arithmeticJointFinite_of_nonmeagre_representations (h : ¬ IsMeagre (S.M.value ⁻¹' {x | V.RepresentsAt W x}))
    (hS : S.M.StableOverAlgebraics) (hv : S.ArithmeticJointFinite V.asWeighted) : S.ArithmeticJointFinite W.asWeighted := by
  obtain ⟨z⟩ := (inferInstance : Nonempty S.X)
  obtain ⟨_,_,hb,⟨B⟩⟩ := W.exists_adjointSubsystem S.smooth z
  have he (x) : W.pointOrbitRank x = B.variation.pointOrbitRank x := by
    letI := S.M.t1
    rw [← W.domain_point x,← B.variation.domain_point x,B.generic_orbit hb]
  apply (S.arithmeticJointFinite_iff_of_point_rank hS W.asWeighted B.weighted
    (W.endSubsystem_representation S.smooth z B) he).mpr
  exact S.arithmeticJointFinite_of_representation hS V.asWeighted B.weighted
    (V.representation_endomorphisms.trans (generic_end_quotient_of_nonmeagre h B hb).representation) hv

end
end ZilberPink.Coordinates.Variation

namespace ZilberPink.Legendre.Factors

open Coordinates
noncomputable section

variable {S : ModelObj} {k r : ℕ} {V : Fin k → Variation S.M 2} (h : ∀ i, (V i).IsElliptic)
    {W : Variation S.M r}

theorem finite_optima_of_elliptic_representations {A : Set S.X} (hA : IsClosed A)
    (ha : ∀ Y ∈ maximalMembers (inside A), (ellipticSum h).V.data.a Y ≤ 2)
    (hw : ¬ IsMeagre (S.M.value ⁻¹' {x | (ellipticSum h).V.RepresentsAt W x})) :
    (optima W.data.e (inside A)).Finite :=
  (ellipticSum_finite_optima h hA ha).subset (Variation.optima_subset_of_nonmeagre_representations hw _)

theorem zilberPink_of_elliptic_representations (ha : (ellipticSum h).V.data.a (whole S.X) ≤ 2)
    (hw : ¬ IsMeagre (S.M.value ⁻¹' {x | (ellipticSum h).V.RepresentsAt W x})) :
    Variation.PullbackZilberPink (A:=S) W :=
  W.pullbackZilberPink_iff.mpr (Variation.finiteOptima_of_nonmeagre_representations hw (ellipticSum_finiteOptima h ha))

end
end ZilberPink.Legendre.Factors
