import ZilberPink.BoundaryProductChart
import ZilberPink.CurveBoundaryCover
import ZilberPink.DyadicIndexConclusion

/-!
# Controlled sector markings on powers of smooth curves

Finite boundary covers are preserved by Segre products. In
particular on powers of smooth stable curves the sector
marking, depth bound and orbit reference for separated
samples require no additional boundary charts.
-/

namespace ZilberPink.Coordinates

open Set Filter Tensor
noncomputable section

namespace ProjectiveModel

variable {X T : Type} [TopologicalSpace X] [IrreducibleSpace X] [TopologicalSpace T] [IrreducibleSpace T]
    {n m : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}

theorem HasBoundaryAtlas.segre (h : M.HasBoundaryAtlas) (k : N.HasBoundaryAtlas) :
    (M.segre N).HasBoundaryAtlas := by
  classical
  obtain ⟨C,hC⟩ := h
  obtain ⟨E,hE⟩ := k
  refine ⟨C.biUnion (fun D => E.image D.product),fun x => ?_⟩
  obtain ⟨D,hD,hx⟩ := hC x.fst
  obtain ⟨F,hF,hy⟩ := hE x.snd
  exact ⟨D.product F,Finset.mem_biUnion.mpr ⟨D,hD,Finset.mem_image_of_mem _ hF⟩,D.mem_product F hx hy⟩

end ProjectiveModel

namespace ModelObj

variable (B D : ModelObj)

theorem power_boundaryAtlas (hB : B.M.HasBoundaryAtlas) (hD : D.M.HasBoundaryAtlas) (i : ℕ) :
    (D.power B i).M.HasBoundaryAtlas := by
  induction i with
  | zero => exact hD
  | succ i ih => exact ih.segre hB

theorem ordinary_boundaryAtlas (hB : B.M.HasBoundaryAtlas) (i : ℕ) : (origin.power B i).M.HasBoundaryAtlas :=
  B.power_boundaryAtlas origin hB
    (origin.M.hasBoundaryAtlas_of_compact origin.smooth (Ambient.projective 1).classicallyCompact) i

theorem ordinary_boundaryAtlas_of_curve (hd : sdim (whole B.X) ≤ 1) (i : ℕ) :
    (origin.power B i).M.HasBoundaryAtlas :=
  B.ordinary_boundaryAtlas (B.M.hasBoundaryAtlas_of_curve B.smooth hd) i

theorem comparedPowers_iff_measured_of_curve {w : ℤ} (W : WeightedVariation B.M w)
    (hB : B.M.StableOverAlgebraics) (hd : sdim (whole B.X) ≤ 1) :
    B.ComparedPowers W ↔ B.MeasuredPowers W :=
  B.comparedPowers_iff_measured_of_boundary W hB (B.ordinary_boundaryAtlas_of_curve hd)

end ModelObj

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {I : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {y : ℕ → X} {c : ℕ}

theorem sector_references_of_atlas (hs : M.Smooth) (hM : M.StableOverAlgebraics) (hC : M.HasBoundaryAtlas)
    (x : X) (hu : Tendsto u (I : Filter ℕ) atTop)
    (hy : ∀ᶠ a in (I : Filter ℕ), M.SeparatedTests (Z a) (u a) ((u a:ℝ)^c) (y a))
    (hi : ∀ᶠ a in (I : Filter ℕ), V.intrinsicHeight (Z a) ≤ u a) :
    ∃ (D : M.BoundaryChart) (S : HolomorphicSector M x D.K D.k) (R : ℝ) (d : ℕ)
      (p : ℕ → D.K) (z : ℕ → Vec D.k) (γ : ∀ a, Path (M.point (y a)) (M.point x)), 0 ≤ R ∧ 0 < d ∧
        ∀ᶠ a in (I : Filter ℕ), y a ∈ D.covered ∧ S.lift (p a,z a) = ⟨M.point (y a),.mk (γ a).symm⟩ ∧
          (∀ i, 1 ≤ (z a i).im ∧ |(z a i).re| ≤ R) ∧ 1+‖z a‖ ≤ (u a:ℝ)^(c+1) ∧
          ∃ (H : Mat r) (hH : Polarized V.weight V.label (V.Q x) H),
            pointBasisHeight V.weight V.label H ≤ (u a)^d ∧
            Filtered.rank (parabolicSpace V.label H)
              (lieSpace (rational_pointGroup V.weight V.label H hH.basis)) = V.data.a (Z a) ∧
            (V.transportedFrame (γ a)).val ∈ orbitFrames V.label (realIdentityGroup (pointGroup V.weight V.label H)) H := by
  obtain ⟨C,h⟩ := hC
  obtain ⟨D,_,S,R,p,z,γ,hR,hS⟩ := ProjectiveModel.exists_sector_samples hs hM x hu (.of_forall fun a => h (y a))
  obtain ⟨d,hd,hb⟩ := V.sector_sample_of_depth hs S (c+1)
  obtain ⟨B,hB⟩ := exists_nat_ge ((1+R)*(1+1/(1:ℝ)))
  refine ⟨D,S,R,d,p,z,γ,hR,hd,?_⟩
  filter_upwards [hy,hi,hS,hu.eventually hb,hu.eventually (eventually_ge_atTop B)] with a hy hi hS hb hB'
  obtain ⟨hm,he,hz,ht⟩ := hS
  have hle := hy.sector_power hR zero_lt_one hz ht (hB.trans (Nat.cast_le.mpr hB'))
  exact ⟨hm,he,fun i => ⟨hz i,(ht i).1⟩,hle,hb _ _ _ _ _ he hz hle hy.1 hi⟩

end Variation
end
end ZilberPink.Coordinates
