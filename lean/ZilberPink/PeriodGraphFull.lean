import ZilberPink.JointDominanceLoops
import ZilberPink.ABPDescent

/-!
# Properness makes a dense matching correspondence surjective
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open TopologicalSpace Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable {C : Type} [TopologicalSpace C] {p : M.Points → C} {q : N.Points → C}
    {R : Set (N.Product M)}

theorem full_of_proper_match (hp : Continuous p) (hq : IsProperMap q) (hR : IsClosed R)
    (ha : ∀ u ∈ R, q (N.point u.fst) = p (M.point u.snd))
    (hd : Dense (M.point '' (Product.snd '' R))) : ∀ x, ∃ t, Product.mk t x ∈ R := by
  let S := (N.segrePoints M) ⁻¹' ((N.segre M).value ⁻¹' R)
  have hS : IsClosed S := (hR.preimage (N.segre M).continuous_value).preimage (N.segrePoints M).continuous
  let D := (fun u : M.Points => (p u,u)) ⁻¹' (Prod.map q id '' S)
  have hD : IsClosed D := ((hq.universally_closed M.Points) S hS).preimage (hp.prodMk continuous_id)
  have he : M.point '' (Product.snd '' R) ⊆ D := by
    rintro _ ⟨_,⟨u,hu,rfl⟩,rfl⟩
    exact ⟨(N.point u.fst,M.point u.snd),hu,Prod.ext (ha u hu) rfl⟩
  intro x
  obtain ⟨⟨y,t⟩,ht,he⟩ := closure_minimal he hD (hd (M.point x))
  have ht' : t = M.point x := congrArg Prod.snd he
  subst t
  exact ⟨N.value y,ht⟩

end
end ZilberPink.Coordinates.ProjectiveModel
