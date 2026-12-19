import ZilberPink.ABQTransfer
import ZilberPink.ABGDensity

/-!
# Transfer through the common polynomial quotient

Containment and density through a fixed degree identify
both function lattices. On the intersection of matrix
images the evaluation rows correspond.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace MatrixRows

variable {Γ Ξ : Type} [Group Γ] [Group Ξ] {r : ℕ}
    (σ : Γ →* Matrix (Fin r) (Fin r) R) (τ : Ξ →* Matrix (Fin r) (Fin r) R) (d : ℕ)
    {K : Type} [Field K] [Algebra R K] {G : Set (Matrix (Fin r) (Fin r) K)}

def commonGroup : Subgroup Γ := τ.toHomUnits.range.comap σ.toHomUnits

theorem index_commonGroup : (commonGroup σ τ).index = τ.toHomUnits.range.relIndex σ.toHomUnits.range :=
  Subgroup.index_comap _ _

theorem exists_equiv_common (hK : Function.Injective (algebraMap R K))
    (hσ : ∀ g, (σ g).map (algebraMap R K) ∈ G) (hτ : ∀ g, (τ g).map (algebraMap R K) ∈ G)
    (hs : DenseAtDegree σ d G) (ht : DenseAtDegree τ d G) :
    ∃ f : lattice σ d ≃ₗ[R] lattice τ d, (action σ d).IncludesRows (action τ d) f (commonGroup σ τ) := by
  obtain ⟨s,h₁⟩ := exists_quotient_equiv σ d G hK hσ hs
  obtain ⟨t,h₂⟩ := exists_quotient_equiv τ d G hK hτ ht
  refine ⟨s.symm.trans t,fun g hg => ?_⟩
  obtain ⟨j,hj⟩ := hg
  have he : τ j = σ g := congrArg Units.val hj
  refine ⟨j,fun x => ?_⟩
  obtain ⟨y,rfl⟩ := s.surjective x
  obtain ⟨p,rfl⟩ := (evaluate d G).ker.mkQ_surjective y
  rw [LinearEquiv.trans_apply,s.symm_apply_apply,h₂,h₁,he]

end MatrixRows

end
end ZilberPink.DyadicOrbit
