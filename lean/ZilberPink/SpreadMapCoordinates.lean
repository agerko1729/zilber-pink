import ZilberPink.SpreadRange
import ZilberPink.FaithfulPiece

/-!
# Spreading a dense open inside a stable ambient model

Keep the invariant ambient range and the auxiliary
coordinates detecting the fiber group simultaneously.
-/

namespace ZilberPink.Coordinates

open Set Topology Filter Function PathCover
open scoped Topology
noncomputable section

def ModelObj.SpreadsMap (A : ModelObj) {X : Type} [TopologicalSpace X] {n : ℕ}
    (M : ProjectiveModel X n) (f : A.X → X) : Prop :=
  ∀ z : A.X, ∃ (D : FaithfulSpread A z) (k : D.S.X → X), D.S.M.RegularInCharts M k ∧ k ∘ D.i = f

namespace Spread

theorem Data.attach_injective {A : ModelObj} {z : A.X} (D : Data A z) (G : AmbientOpen A)
    (h : Injective (FundamentalGroup.map G.embed (A.M.point z))) :
    Injective (D.attach G).pointed.fiberLoops := by
  rw [← D.toOpen_comp G,loops_comp] at h
  exact fun _ _ h' => h (congrArg (FundamentalGroup.map (D.toOpen G) _) h')

namespace Data.Chart.Test

variable {A : ModelObj} {z : A.X} {D : Data A z} {F : D.Chart} (R : F.Test)

theorem auxiliary_injective (hc : IsCoveringMap R.projection)
    (hi : ∀ x : R.baseFiber, Injective (FundamentalGroup.map
      (⟨Subtype.val,continuous_subtype_val⟩ : C(R.baseFiber,R.plane)) x))
    (a : R.obj.X) : Injective (FundamentalGroup.map R.auxiliary.embed (R.obj.M.point a)) := by
  let b := D.T.obj.M.point D.b
  have hmem (x : R.domain) (hx : R.toBase x = b) : R.projection x ∈ R.baseFiber := by
    change HodgeSum.left (R.projection x).val = _
    rw [R.split,hx]
    rfl
  have ho (x : R.domain) (hx : R.toBase x = b) :
      ∀ᶠ y in 𝓝 x, R.projection y ∈ R.baseFiber → R.toBase y = b := by
    have ht : Tendsto R.toBase (𝓝 x) (𝓝 b) := hx ▸ R.toBase.continuous.tendsto x
    exact (ht.eventually (D.T.obj.M.project_isolated F.i F.u F.section_base)).mono fun y hy he =>
      hy ((R.split y).symm.trans he)
  have hj := loops_injective_projected R.projection R.inject R.toBase R.baseFiber b hc R.embedding
    R.range_inject hmem ho hi (R.obj.M.point a)
  rw [← R.read_comp,loops_comp] at hj
  exact fun _ _ he => hj (congrArg (FundamentalGroup.map R.read _) he)

end Data.Chart.Test

theorem exists_piece_over {A : ModelObj} {X : Type} [TopologicalSpace X] {M : ProjectiveModel X A.n}
    {g : X → A.ambient.X} {f : A.X → X} (h : M.SameCoordinates A.ambient.M g)
    (hs : M.StableOverAlgebraics) (hf : g ∘ f = A.intoAmbient) :
    ∃ P : SmoothPiece A (whole A.X), P.B.SpreadsMap M (f ∘ P.val) := by
  obtain ⟨D⟩ := exists_data A (Classical.arbitrary A.X)
  obtain ⟨F⟩ := D.exists_chart
  obtain ⟨p,hp,ha,hcov⟩ := F.L.obj.exists_coordinate_cover F.k F.q F.L.stable F.sectionAt
  obtain ⟨q,hq,hqa,hsub,hi⟩ := exists_relative_injective p hp ha
  let R : F.Test := ⟨q,hq,hqa⟩
  have hc : IsCoveringMap R.projection := (hcov R.plane R.isOpen_plane (fun t ht => hsub t ht)).1
  refine ⟨R.piece,fun z => ?_⟩
  have ht : g ∘ (f ∘ R.val) = R.obj.intoAmbient := by rw [← comp_assoc,hf]; rfl
  obtain ⟨L,hL⟩ := exists_data_over (A := R.obj) (z := z) h hs ht
  let E := L.attach R.auxiliary
  have he : ∀ y ∈ E.U ∩ E.H, y.snd ∈ range g := fun y hy =>
    hL (L.original R.auxiliary y) ⟨hy.1.1,hy.2⟩
  obtain ⟨k,hk,heq⟩ := E.exists_map h ht he
  refine ⟨⟨E.pointed,E.exact_loops,?_⟩,k,hk,heq⟩
  exact L.attach_injective _ (R.auxiliary_injective hc (hi _) z)

end Spread
end
end ZilberPink.Coordinates
