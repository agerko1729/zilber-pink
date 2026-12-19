import ZilberPink.MultisectionIndex
import ZilberPink.MultisectionMarking
import ZilberPink.HorizontalCoverInclusion

/-!
# The exact Hodge realization criterion for a dominant map

For a dominant regular map, the complex Betti embedding
problem for the moving part is equivalent to realizing
it with an actual polarized weight-zero variation on the
entire target. Both are equivalent to finiteness of the
original monodromy image of the kernel.
-/

namespace ZilberPink.Coordinates

open Set Function
noncomputable section

variable {A B : ModelObj} {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)
    {r : ℕ} {V : Variation A.M r} {z : A.X} (E : V.MonodromySplit A.smooth z)

def Variation.FiniteKernelImage (V : Variation A.M r) (z : A.X) : Prop :=
  (V.piMatrices (A.M.point z) '' ((hf.loops z).ker : Set (A.M.Loops z))).Finite

theorem BettiInclusion.kills_kernel {G H : Type} [Group G] [Group H] {i : G →* H} {σ : G →* Mat r}
    (h : BettiInclusion i σ) (g : G) (hg : i g = 1) : σ g = 1 := by
  obtain ⟨_,ρ,X,hi,he⟩ := h
  refine Matrix.ext_iff_mulVec.mpr fun v => hi ?_
  rw [Matrix.mulVec_mulVec,← he,hg,map_one,Matrix.one_mul,Matrix.one_mulVec]

theorem Variation.MonodromySplit.finiteKernel_iff_betti (hd : DenseRange f) :
    V.FiniteKernelImage hf z ↔ BettiInclusion (hf.loops z) (E.moving.variation.piMatrices (A.M.point z)) := by
  rw [FiniteKernelImage,E.finite_on_normal_iff]
  exact ⟨BettiInclusion.of_kernel _ _ (hf.finiteIndex_of_denseRange hd _),fun h g hg => h.kills_kernel g hg⟩

theorem Variation.MonodromySplit.finiteKernel_iff_hodge (hd : DenseRange f) :
    V.FiniteKernelImage hf z ↔ ∃ W : WeightedVariation B.M 0,
      (W.V.pullback hf).LoopInclusion E.moving.variation z := by
  constructor
  · intro h
    let U := E.moving.variation
    have hk : ∀ g, hf.loops z g = 1 → U.piMatrices (A.M.point z) g = 1 :=
      (E.finite_on_normal_iff _).mp h
    obtain ⟨R⟩ := hf.exists_multisection hd
    obtain ⟨D⟩ := U.exists_monodromySplit_smooth A.smooth R.z
    obtain ⟨W,hW⟩ := R.exists_hodge_inclusion D (U.kernel_change_point hf z hk R.z)
    have he : (W.V.pullback hf).LoopInclusion D.moving.variation R.z := hW
    obtain ⟨F⟩ := U.exists_monodromySplit_smooth A.smooth z
    exact ⟨W,((he.change_point z).trans (F.loopInclusion_change D)).trans (E.loopInclusion_bracket F)⟩
  rintro ⟨W,X,hi,he⟩
  apply (E.finiteKernel_iff_betti hf hd).mpr
  rw [W.V.piMatrices_pullback] at he
  exact ⟨W.r,W.V.piMatrices (B.M.point (f z)),X,hi,he⟩

theorem Variation.MonodromySplit.exists_dominant_comparison (hd : DenseRange f) (h : V.FiniteKernelImage hf z) :
    ∃ W : WeightedVariation B.M 0, (W.V.pullback hf).LocalHodgeRepresentation E.moving.variation := by
  obtain ⟨W,hW⟩ := (E.finiteKernel_iff_hodge hf hd).mp h
  obtain ⟨J,hJ⟩ := hW.loopMap
  exact ⟨W,E.representation_of_loopMap hJ W.weight⟩

theorem Variation.FiniteKernelImage.finiteOptima (h : V.FiniteKernelImage hf z)
    (hd : DenseRange f) (hB : B.M.StableOverAlgebraics)
    (ha : ∀ W : WeightedVariation B.M 0, B.ArithmeticJointFinite W) : V.FiniteOptima := by
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth A.smooth z
  obtain ⟨W,hW⟩ := D.exists_dominant_comparison hf hd h
  exact D.finiteOptima_iff.mp (A.finiteOptima_plus_of_representation_joint B W D.moving.weighted
    D.fixed.weighted hf hB hW D.zero (ha W))

end
end ZilberPink.Coordinates
