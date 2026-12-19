import ZilberPink.ABGIndex
import ZilberPink.ABGLevel

/-!
# A finite-index subgroup congruent to one modulo four

A sufficiently deep level in the enlarged lattice is
congruent to one modulo four on the original lattice.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]
variable {E Γ : Type} [AddCommGroup E] [Module R E] [Group Γ]

namespace Action

variable (A : Action Γ E)

def restrict (H : Subgroup Γ) : Action H E := ⟨A.ρ.comp H.subtype,A.e⟩

def operators : Γ →* Module.End R E := LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp A.ρ

def Congruent (g : Γ) : Prop := ∃ T : Module.End R E, A.operators g = 1 + (4:R) • T

variable [Module.Free R E] [Module.Finite R E]

theorem exists_congruence (h : A.Separates) :
    ∃ H : Subgroup Γ, H.index ≠ 0 ∧ ∀ g ∈ H, A.Congruent g := by
  obtain ⟨t,_,_,_,ht,_⟩ := A.exists_index h
  obtain ⟨S⟩ := A.exists_translates h
  refine ⟨A.level (t+2),(S.index_level_le _).1.ne',fun g hg => ?_⟩
  have he (v : E) : ∃ w : E, A.ρ g v = v+(4:R) • w := by
    let L := multiples A.Enlargement (t+2)
    have hf : L.mkQ (A.embedding (A.ρ g v)) = L.mkQ (A.embedding v) := by
      rw [← act_embedding,← bandAct_mkQ]
      exact DFunLike.congr_fun (show A.bandAction (t+2) g = 1 from hg) _
    obtain ⟨y,hy⟩ := (Submodule.Quotient.eq _).mp hf
    change (2:R)^(t+2) • y = A.embedding (A.ρ g v) - A.embedding v at hy
    obtain ⟨w,hw⟩ := ht (show (2:R)^t • y ∈ multiples A.Enlargement t from ⟨y,rfl⟩)
    refine ⟨w,A.embedding_injective h ?_⟩
    rw [map_add,map_smul,hw,smul_smul,show (4:R)*2^t = 2^(t+2) by rw [pow_add]; ring,hy]
    abel
  let b := finBasis R E
  choose f hf using fun i => he (b i)
  refine ⟨b.constr R f,b.ext fun i => ?_⟩
  change A.ρ g (b i) = b i + (4:R) • (b.constr R f) (b i)
  rw [b.constr_basis,hf]

end Action

end
end ZilberPink.DyadicOrbit
