import ZilberPink.LevelReturnMarked

/-!
# The Galois group fixes a curve marked over the field of its equations
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic

open Set Function Module Filter RiemannCover Trace GaloisPacket
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)

theorem constants_of_defined {A : SubfieldQ} (hp : ∀ a ∈ P, InField A a)
    (hb : Model.Defined A (G.planeMark x)) : A.fixingSubgroup ≤ (hG.inclusion hx).range := by
  intro g hg
  have hf (a : Kbar) (ha : InField A a.val) : g a = a := by
    obtain ⟨b,hb,he⟩ := ha
    exact (A.mem_fixingSubgroup_iff g).mp hg a (Subtype.ext he ▸ hb)
  have hw : g ∈ RiemannCover.galoisGroup (G.planePoint x) := by
    apply (RiemannCover.mem_galoisGroup hG.punctures (hG.planePoint_algebraic hx) g).mpr
    refine ⟨fun a ha => ?_,fun a => ⟨fun ha => ?_,fun ha => ?_⟩⟩
    · have ht : InField A (G.planePoint x).val := hb.1 0
      rw [hf a (ha.symm ▸ ht),ha]
    · rwa [hf a (hp _ ha)]
    have he := g.injective (hf (g a) (hp _ ha))
    rwa [he] at ha
  let t : RiemannCover.galoisGroup (G.planePoint x) := ⟨g,hw⟩
  let σ := extension t
  obtain ⟨e,he⟩ := hb.pointed σ ⟨σ.property,g,hg,extends_extension t⟩
  exact ⟨⟨t,hG.mem_galoisGroup_of_conjugate hx t σ (extends_extension t) e he⟩,rfl⟩

end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic
