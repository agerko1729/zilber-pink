import ZilberPink.PeriodGroupWitness
import ZilberPink.AAGOpenClosed
import ZilberPink.ABPTensor
import ZilberPink.SPRegular

/-!
# Descent of transported point groups along an algebraic correspondence
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

open ProjectiveModel
variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

variable [IrreducibleSpace X] (V : Variation M r) (W : Variation N r)
    {R : Set (N.Product M)}

theorem Variation.closedTransported_of_relation (hs : M.Smooth) (hR : IsClosed R)
    (hf : ∀ x, ∃ t, Product.mk t x ∈ R) (hW : W.ClosedTransported)
    (he : ∀ u ∈ R, GroupAgreement (V.Q u.snd) (V.markedGroup u.snd u.snd)
      (W.Q u.fst) (W.markedGroup u.fst u.fst)) : V.ClosedTransported := by
  let hi := ((N.segre M).sameCoordinates_onOpenClosed isOpen_univ hR).regular
  let F := (N.regular_snd M).comp hi
  let G := (N.regular_fst M).comp hi
  have hd : Surjective (Product.snd ∘ (Subtype.val : ↥(univ ∩ R) → N.Product M)) := by
    intro x
    obtain ⟨t,ht⟩ := hf x
    exact ⟨⟨⟨t,x⟩,mem_univ _,ht⟩,rfl⟩
  apply (V.closedTransported_iff_pullback F hd hs.2).mpr
  refine (V.pullback F).closedTransported_of_pullback W G.continuous ?_ hW
  exact fun u => ⟨u,u.1.fst,(V.pullback F).covers u,W.covers u.1.fst,he u.1 u.2.2⟩

end
end ZilberPink.Coordinates
