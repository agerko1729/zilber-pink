import ZilberPink.RestrictedLevelRoutes
import ZilberPink.RestrictedLevelSubgroup
import ZilberPink.ArithmeticFiniteness

/-! Principal arithmetic levels inside the integral generic group. -/

namespace ZilberPink.Coordinates.Variation

open Function Set RationalChange
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth) (z : X) (l : ℕ)

/-- Domain-preserving integral generic elements congruent to the identity. -/
def principalDomainGroup : Subgroup (RationalChange r) :=
  principalGroup (V.integralDomainGroup hs z) (fun _ he => he.1.1) l

theorem mem_principalDomainGroup (e : RationalChange r) :
    e ∈ V.principalDomainGroup hs z l ↔ e ∈ V.integralDomainGroup hs z ∧ e.Principal l :=
  mem_principalGroup _ _ _ _

theorem principalDomainGroup_le : V.principalDomainGroup hs z l ≤ V.integralDomainGroup hs z :=
  principalGroup_le _ _ _

theorem principalDomainGroup_index [NeZero l] :
    0 < (V.principalDomainGroup hs z l).relIndex (V.integralDomainGroup hs z) ∧
      (V.principalDomainGroup hs z l).relIndex (V.integralDomainGroup hs z) ≤ l^(r*r) :=
  principalGroup_index _ _ _

theorem arithmeticLevel_principal [NeZero l] : V.ArithmeticLevel hs z (V.principalDomainGroup hs z l) := by
  have hi := V.principalDomainGroup_le hs z l
  refine ⟨V.preservesDomain_iff.mpr (le_trans hi inf_le_right),?_,(V.principalDomainGroup_index hs z l).1.ne'⟩
  rw [Subgroup.relIndex_eq_one.mpr hi]
  exact one_ne_zero

theorem monodromy_le_principal (hl : l = 3 ∨ l = 4) (h : ∀ e ∈ V.monodromyGroup z, e.Principal l) :
    V.monodromyGroup z ≤ V.principalDomainGroup hs z l := by
  intro e he
  have hi : e.integral := by
    obtain ⟨γ,rfl⟩ := he
    exact V.transportChange_integral γ
  exact (V.mem_principalDomainGroup hs z l e).mpr
    ⟨⟨⟨hi,V.principal_monodromy hs he hl (h e he)⟩,V.monodromy_le_domainStabilizer hs z he⟩,h e he⟩

include hs in
theorem exists_dominant_principalLevel (hl : l = 3 ∨ l = 4) :
    ∃ (B : ModelObj) (f : B.X → X) (hf : B.M.RegularInCharts M f),
      DenseRange f ∧ ∀ t, (V.pullback hf).monodromyGroup t ≤ (V.pullback hf).principalDomainGroup B.smooth t l := by
  letI : NeZero l := ⟨by omega⟩
  obtain ⟨B,f,hf,hd,h⟩ := V.exists_principal_dominant hs l
  exact ⟨B,f,hf,hd,fun t => (V.pullback hf).monodromy_le_principal B.smooth t l hl (h t)⟩

end
end ZilberPink.Coordinates.Variation
