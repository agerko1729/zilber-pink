import ZilberPink.ZilberPinkMain
import ZilberPink.BBTPoint

/-!
# Which levels are available on the given base?
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {B : ModelObj} {r : ℕ} {D : StalkVariation B.M r} {z : B.X}
  {Γ : Subgroup (RationalChange r)} {hg : D.atlas.monodromyGroup z ≤ Γ}

theorem exists_generic_level_iff (V : Variation B.M r) (x : B.X) :
    (∃ H, V.monodromyGroup x ≤ H ∧ V.ArithmeticLevel B.smooth x H ∧
      ∀ e ∈ H, e.l ∈ V.genericGroup x) ↔ ∀ e ∈ V.monodromyGroup x, e.l ∈ V.genericGroup x := by
  constructor
  · rintro ⟨H,hi,_,hf⟩ e he
    exact hf e (hi he)
  intro h
  have hi : V.monodromyGroup x ≤ V.integralDomainGroup B.smooth x := by
    rintro _ ⟨γ,rfl⟩
    exact ⟨⟨V.transportChange_integral γ,h _ ⟨γ,rfl⟩⟩,V.monodromy_le_domainStabilizer B.smooth x ⟨γ,rfl⟩⟩
  refine ⟨_,hi,?_,fun _ he => he.1.2⟩
  have hl : V.ArithmeticLevel B.smooth x (V.monodromyGroup x ⊔ V.integralDomainGroup B.smooth x) :=
    ⟨V.preservesDomain_sup_integralDomainGroup B.smooth x,V.integralDomainGroup_commensurable_sup B.smooth x⟩
  rwa [sup_eq_right.mpr hi] at hl

/-- This version allows domain-preserving finite extensions. At least one
such level exists for every variation on the original base. -/
def AllLevelLocusConjecture : Prop :=
  ∀ (B : ModelObj) (r : ℕ) (D : StalkVariation B.M r) (z : B.X) (Γ : Subgroup (RationalChange r))
    (hg : D.atlas.monodromyGroup z ≤ Γ), D.atlas.ArithmeticLevel B.smooth z Γ → LocusAtLevel B D z Γ hg

theorem allLevelLocusConjecture_iff :
    AllLevelLocusConjecture ↔ AlgebraicPeriodModels ∧ PairProjector.ComplexEstimate := by
  rw [← algebraicZilberPink_iff_pairProjectors]
  constructor
  · intro h
    constructor
    · intro B r D z Γ hg hl
      obtain ⟨T,i,j,m,N,F,hd,_⟩ := h B r D z Γ hg hl
      exact ⟨T,i,j,m,N,F,hd⟩
    · intro B r D z Γ hg hl T _ _ m N F hd
      exact (locusAtLevel_iff_finite (B:=B) (D:=D) F hl hd).mp (h B r D z Γ hg hl)
  intro h B r D z Γ hg hl
  obtain ⟨T,i,j,m,N,F,hd⟩ := h.1 B r D z Γ hg hl
  letI := i
  letI := j
  exact locusAtLevel_of_finite (B:=B) (D:=D) F hd (h.2 B r D z Γ hg hl T m N F hd)

theorem locusAtLevel_of_periodZero (hl : D.atlas.ArithmeticLevel B.smooth z Γ)
    (h : D.atlas.data.p (whole B.X) = 0) : LocusAtLevel B D z Γ hg := by
  obtain ⟨F,hd⟩ := D.atlas.exists_pointFactor B.smooth hg hl.domain h
  apply locusAtLevel_of_finite (B:=B) (D:=D) F hd
  rw [← F.atypical_eq hl.domain hd]
  exact analyticZilberPink_small_or_full B D z Γ hg hl (.inr (.inl h))

end
end ZilberPink.Coordinates
