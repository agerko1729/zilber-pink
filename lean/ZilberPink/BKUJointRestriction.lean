import ZilberPink.BKUAnchorSimpleNormal
import ZilberPink.BKUCrossMonodromy
import ZilberPink.BKUFiberBranchMoving
import ZilberPink.MKAdjoint

/-!
# The monodromy orbit dimension on a subvariety is independent of its smooth presentation
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {A B C : ModelObj} {r : ℕ} (V : Variation A.M r) {f : B.X → A.X}
    (hf : B.M.RegularInCharts A.M f)

theorem monodromyOrbitRank_constant (x y : A.X) : V.monodromyOrbitRank x = V.monodromyOrbitRank y := by
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth A.smooth x
  exact (D.orbitRank_at x).trans (D.orbitRank_at y).symm

theorem monodromyOrbitRank_le_of_dense_preimage {g : C.X → A.X} (hg : C.M.RegularInCharts A.M g)
    (hd : Dense (g ⁻¹' range f)) (x : B.X) (y : C.X) :
    (V.pullback hg).monodromyOrbitRank y ≤ (V.pullback hf).monodromyOrbitRank x := by
  obtain ⟨D,u,v,hu,hv,ht,he⟩ := hf.exists_dominant_lift_of_dense hg hd
  obtain ⟨z,_⟩ := (whole D.X).isIrreducible.1
  have h : (V.pullback hf).pullback hu = (V.pullback hg).pullback hv :=
    V.pullback_comp_eq hf hu (hg.comp hv) he
  rw [(V.pullback hg).monodromyOrbitRank_constant y (v z),
    (V.pullback hf).monodromyOrbitRank_constant x (u z)]
  have hp : ((V.pullback hg).pullback hv).monodromyOrbitRank z = (V.pullback hg).monodromyOrbitRank (v z) := by
    unfold monodromyOrbitRank
    rw [(V.pullback hg).pullback_monodromy_lie_of_dense hv ht z]
    rfl
  rw [←hp,←h]
  exact Filtered.rank_mono _ ((V.pullback hf).lie_monodromy_pullback_le hu z)

/-- The filtered rank of algebraic monodromy along Y.
Any smooth parameterization with dense image gives this number. -/
def restrictedMonodromyRank (Y : Subvariety A.X) : ℤ :=
  let P := AnchorSpread.piece A Y
  (V.pullback P.regular).monodromyOrbitRank (Classical.arbitrary P.B.X)

theorem restrictedMonodromyRank_eq {Y : Subvariety A.X}
    (he : hf.imageClosure (whole B.X) = Y) (x : B.X) :
    V.restrictedMonodromyRank Y = (V.pullback hf).monodromyOrbitRank x := by
  let P := AnchorSpread.piece A Y
  have hs : closure (range f) = (Y : Set A.X) := by
    rw [←he]
    change closure (range f) = closure (f '' univ)
    rw [image_univ]
  exact le_antisymm (V.monodromyOrbitRank_le_of_dense_preimage hf P.regular (P.dense_preimage hs) x _)
    (V.monodromyOrbitRank_le_of_dense_preimage P.regular hf (P.dense_above hf hs) _ x)

theorem pullback_restrictedMonodromyRank (Y : Subvariety B.X) :
    (V.pullback hf).restrictedMonodromyRank Y = V.restrictedMonodromyRank (hf.imageClosure Y) := by
  let P := AnchorSpread.piece B Y
  have he : (hf.comp P.regular).imageClosure (whole P.B.X) = hf.imageClosure Y := by
    apply SetLike.coe_injective
    change closure ((f ∘ P.val) '' univ) = _
    rw [image_univ,P.closure_projection hf]
  exact (V.restrictedMonodromyRank_eq (hf.comp P.regular) he (Classical.arbitrary P.B.X)).symm

theorem restrictedMonodromyRank_bounds (Y : Subvariety A.X) :
    V.data.p Y ≤ V.restrictedMonodromyRank Y ∧ V.restrictedMonodromyRank Y ≤ V.data.a Y := by
  let P := AnchorSpread.piece A Y
  let W := V.pullback P.regular
  let z := Classical.arbitrary P.B.X
  obtain ⟨D⟩ := W.exists_monodromySplit_smooth P.B.smooth z
  have hm : W.data.p (whole P.B.X) ≤ W.monodromyOrbitRank z :=
    (D.period_le_moving _).trans_eq (D.orbitRank_at z).symm
  have hr : W.monodromyOrbitRank z ≤ W.data.a (whole P.B.X) :=
    (Filtered.rank_mono _ (W.lie_algebraicMonodromy_le P.B.smooth z)).trans_eq (W.domain_eq_generic_rank z).symm
  rw [V.pullback_period P.regular A.smooth _,P.image_of_whole] at hm
  rw [(V.pullback_ranks P.regular A.smooth _).2,P.image_of_whole] at hr
  exact ⟨hm,hr⟩

end
end ZilberPink.Coordinates.Variation
