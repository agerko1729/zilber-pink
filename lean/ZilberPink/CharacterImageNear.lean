import ZilberPink.CharacterOpenImage

/-!
# Finiteness on the image after moving the label by arbitrarily little
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

namespace Family
variable {B C U A : Type} [TopologicalSpace B] [LocPathConnectedSpace B]
    [TopologicalSpace C] [LocPathConnectedSpace C] [TopologicalSpace U] [LocPathConnectedSpace U]
    {q : ℕ} (D : Family B q) (E : Family C q) (f : C(U,B)) (g : C(U,C))

theorem finite_near_image (h : (D.pull f).X = (E.pull g).X) (hf : DenseRange f)
    (hi : ∀ u, (FundamentalGroup.map g u).range.FiniteIndex)
    (b : (D.sheets A).Total) (hb : D.stabilizer b = ⊤) {N : Set (D.sheets A).Total} (hN : N ∈ 𝓝 b) :
    ∃ a : ((D.pull f).sheets A).Total, Joined b (D.forward f a) ∧ D.forward f a ∈ N ∧
      let c := E.forward g (relabel h a)
      ((E.sheets A).reached c c.proj).Finite ∧
        ((E.sheets A).reached c c.proj).ncard ≤ (FundamentalGroup.map g a.proj).range.index := by
  let H := D.system b
  have hn : D.includeSystem b ⁻¹' N ∈ 𝓝 (D.start b) :=
    (D.continuous_include b).continuousAt.preimage_mem_nhds hN
  have hh := H.covering.isOpenMap.image_mem_nhds hn
  obtain ⟨_,⟨⟨x,t⟩,ht,rfl⟩,u,hu⟩ := mem_closure_iff_nhds.mp (hf b.proj) _ hh
  change f u = x at hu
  subst x
  let a : ((D.pull f).sheets A).Total := ⟨u,t.val⟩
  exact ⟨a,t.property,ht,D.finite_on_image E f g h a hb t.property (hi u)⟩

end Family
end
end ZilberPink.Energy.Characters
