import ZilberPink.CharacterChoices

/-!
# Finite trace orbit on the image of an open piece after moving the marked point
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

namespace Family
variable {B C U A : Type} [TopologicalSpace B] [LocPathConnectedSpace B] {q : ℕ} (D : Family B q)

theorem index_joined {a b : (D.sheets A).Total} (h : Joined a b) :
    (D.stabilizer a).index = (D.stabilizer b).index := by
  have ht : (D.sheets A).reached a b.proj = (D.sheets A).reached b b.proj :=
    Set.ext fun _ => ⟨fun k => h.symm.trans k,fun k => h.trans k⟩
  obtain ⟨γ⟩ := h
  have hc := Nat.card_congr (D.along a (γ.map (D.sheets A).continuous_proj))
  rw [D.index_eq_card,D.index_eq_card,← ht]
  simpa only [Nat.card_coe_set_eq] using hc

theorem fixed_joined {a b : (D.sheets A).Total} (h : Joined a b) (hf : D.stabilizer a = ⊤) :
    D.stabilizer b = ⊤ := by
  apply Subgroup.index_eq_one.mp
  rw [← D.index_joined h,hf,Subgroup.index_top]

variable [TopologicalSpace C] [LocPathConnectedSpace C] [TopologicalSpace U] [LocPathConnectedSpace U]
    (E : Family C q) (f : C(U,B)) (g : C(U,C))

/-- No size estimate at the moved point or on the index on the target is required. -/
theorem finite_on_image (h : (D.pull f).X = (E.pull g).X)
    (a : ((D.pull f).sheets A).Total) {b : (D.sheets A).Total}
    (hb : D.stabilizer b = ⊤) (ha : Joined b (D.forward f a))
    (hi : (FundamentalGroup.map g a.proj).range.FiniteIndex) :
    let c := E.forward g (relabel h a)
    ((E.sheets A).reached c c.proj).Finite ∧
      ((E.sheets A).reached c c.proj).ncard ≤ (FundamentalGroup.map g a.proj).range.index := by
  have hh : (D.pull f).stabilizer a = ⊤ := by
    rw [D.stabilizer_pull,D.fixed_joined ha hb]
    exact Subgroup.comap_top _
  have ht : ((E.pull g).stabilizer (relabel h a)).index = 1 :=
    Subgroup.index_eq_one.mpr ((stabilizer_relabel h a).trans hh)
  have hf : ((E.pull g).stabilizer (relabel h a)).FiniteIndex := by
    rw [Subgroup.finiteIndex_iff,ht]
    exact one_ne_zero
  obtain ⟨hk,hr⟩ := E.finite_orbit_of_pull g (relabel h a) hi hf
  rw [ht,one_mul] at hr
  exact ⟨hk,hr⟩

end Family

end
end ZilberPink.Energy.Characters
