import ZilberPink.ShortBandQuotient
import ZilberPink.ABGLevel
import ZilberPink.ABGCopies

/-!
# Reading every shorter band from a bounded finite quotient
-/

namespace ZilberPink.ShortBand

open Function Set Module Trace
noncomputable section

open DyadicOrbit

variable {Γ Δ E : Type} [Group Γ] [Group Δ] [AddCommGroup E] [Module ℤ_[2] E]
    {A : Action Δ E} (S : A.Translates) (B : Subgroup Γ) (f : B →* Δ) (m : ℕ) {H : Type} [Group H]

def Reads (ρ : Completion Γ →* H) : Prop :=
  ∀ (a : B) (b : Γ), ρ (eta Γ b) = ρ (eta Γ a.val) → ∃ hb : b ∈ B, S.mark m (f ⟨b,hb⟩) = S.mark m (f a)

theorem exists_reading [B.FiniteIndex] :
    ∃ (H : Type) (_ : Group H) (_ : Finite H) (_ : TopologicalSpace H) (_ : DiscreteTopology H)
      (ρ : Completion Γ →* H), Continuous ρ ∧ Nat.card ρ.range ≤ (2^(m*(finrank ℤ_[2] E)^2)*B.index)^B.index ∧
      Reads S B f m ρ := by
  let U := (A.level m).comap f
  haveI : (A.level m).Normal := inferInstanceAs ((A.bandAction m).ker.Normal)
  haveI : U.Normal := inferInstanceAs (((A.level m).comap f).Normal)
  obtain ⟨hpos,hbound⟩ := S.index_level_le m
  have hd : U.index ∣ (A.level m).index := by
    change ((A.level m).comap f).index ∣ _
    rw [Subgroup.index_comap]
    exact Subgroup.relIndex_dvd_index_of_normal _ _
  haveI : U.FiniteIndex := Subgroup.finiteIndex_iff.mpr (ne_of_gt (Nat.pos_of_dvd_of_pos hd hpos))
  obtain ⟨K,g,fg,t,dt,ρ,hc,hp,h⟩ := exists_quotient B U
  letI := g
  letI := fg
  letI := t
  letI := dt
  refine ⟨K,g,fg,t,dt,ρ,hc,le_trans hp ?_,?_⟩
  · gcongr
    exact (Nat.le_of_dvd hpos hd).trans hbound
  intro a b he
  obtain ⟨u,hu,rfl⟩ := h a b he.symm
  refine ⟨B.mul_mem a.property u.property,(S.mark_eq_iff _ _ _).mpr ?_⟩
  change A.bandAction m (f (a*u)) = _
  change A.bandAction m (f u) = 1 at hu
  rw [map_mul,map_mul,hu,mul_one]

variable {S B f m} {ρ : Completion Γ →* H}

theorem Reads.transport (h : Reads S B f m ρ) (g : Δ) (a : B) (ha : S.mark m (f a) = S.mark m g) (b : Γ)
    (hb : ρ (eta Γ b) = ρ (eta Γ a.val)) :
    ∃ ht : b ∈ B, S.mark m (f ⟨b,ht⟩) = S.mark m g ∧
      ∀ c j, j ≤ m → (A.wireRow c j 1).comp (A.wireAct c j (f ⟨b,ht⟩)) = A.wireRow c j g := by
  obtain ⟨ht,hg⟩ := h a b hb
  exact ⟨ht,hg.trans ha,fun c _ hj => S.wire_transport c hj (hg.trans ha)⟩

end
end ZilberPink.ShortBand
