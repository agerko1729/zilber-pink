import ZilberPink.ACGMark
import ZilberPink.ACGGenerate

/-!
# Line comparisons from arithmetic fibers

The two directions have different requirements. The
first uses generation by the geometric group and one
anchor fiber. The second uses nearby arithmetic points.
No exact sequence or arithmetic fiber functor is assumed
to have been constructed here.
-/

namespace ZilberPink.Coordinates.Variation.GenericMark

open Tensor
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {z : X} {Z : Subvariety X} (s : V.GenericMark z Z)
    {Γ : Type} [Group Γ] (τ : Γ →* Matrix (Fin r) (Fin r) ℤ_[2]) (d : ℕ)

/-- All actions are expressed in the same integral marking. -/
def FiberTests : Prop :=
  ∃ (m : ℕ) (_ : M.LocalPlot (Z : Set X) s.x m) (Δ K : Subgroup Γ) (y : X),
    y ∈ (Z : Set X) ∧ M.AlgebraicPoint y ∧ y ∈ V.patch s.x ∧
    V.markedGroup s.x y ⊆ V.markedGroup s.x s.x ∧ Δ ⊔ K = ⊤ ∧
    (∀ g ∈ Δ, (τ g).map (algebraMap ℤ_[2] ℚ_[2]) ∈ RationalLocus.points ℚ_[2] s.group) ∧
    (∀ (G : Set (Mat r)) (D : LineDetector G), D.m = V.testFormat.1 → D.k ≤ 3*V.testFormat.2 →
      D.IsHodge V.weight V.label (s.frameAt y) → D.IsStable (τ.comp K.subtype)) ∧
    M.Near s.x (fun x => x ∈ (Z : Set X) → M.AlgebraicPoint x → x ∈ V.patch s.x ∧
      ∃ H : Subgroup Γ, ∀ (G : Set (Mat r)) (D : LineDetector G),
        D.m = d → D.k ≤ Fintype.card (Slot r d × Slot r d) → D.IsStable (τ.comp H.subtype) →
          D.IsHodge V.weight V.label (s.frameAt x))

variable {s τ d}

theorem FiberTests.comparison (h : s.FiberTests τ d) (hs : M.Smooth) (hM : M.StableOverAlgebraics)
    (hZ : Chow.DefinedOverAlgebraics M.chow (Z : Set X)) : LineComparison τ V.weight V.label s.frame d := by
  obtain ⟨m,L,Δ,K,y,_,_,hy,hgroup,he,hΔ,hK,hH⟩ := h
  constructor
  · intro t G D hm hk hd
    have ha := (s.isHodgeAt_iff D s.x (V.covers s.x)).mp hd
    have hb := (s.isHodgeAt_iff D y hy).mpr (hgroup.trans ha)
    apply D.isStable_of_generate he _ (hK G D hm hk hb)
    have hg := (D.isHodge_iff s.polarized).mp hd
    intro g
    have hj := hΔ g.val g.property
    exact ⟨hj.1,fun p hp => hj.2 p (fun T hT => hp T (hg hT))⟩
  intro G D hm hk hd
  apply (s.isHodge_iff_near D hs hM hZ L).mpr
  refine hH.mono fun x hx hz ha => ?_
  obtain ⟨hp,H,hh⟩ := hx hz ha
  exact ⟨hp,hh G D hm hk (D.stable_subgroup hd H)⟩

end
end ZilberPink.Coordinates.Variation.GenericMark
