import ZilberPink.ABOCover
import ZilberPink.ABOSamples
import ZilberPink.ABMSample

/-!
# Uniform reference heights from local boundary coordinates

One may select a path marking depending only on the base
point. Bounds for arithmetic samples then hold uniformly
over the subvarieties and sufficiently large budgets.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set Tensor
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth) (hM : M.StableOverAlgebraics)

include hs hM in
theorem uniform_reference_of_boundary (x : X) (C : Finset M.BoundaryChart)
    (hC : ∀ y, ∃ D ∈ C, y ∈ D.covered) :
    ∃ γ : ∀ y, Path (M.point y) (M.point x), ∀ c : ℕ, ∃ d : ℕ, 0 < d ∧
      ∀ᶠ u : ℕ in atTop, ∀ (Z : Subvariety X) (y : X),
        M.SeparatedTests Z u ((u:ℝ)^c) y → V.intrinsicHeight Z ≤ u →
        ∃ (H : Mat r) (hH : Polarized V.weight V.label (V.Q x) H),
          pointBasisHeight V.weight V.label H ≤ u^d ∧
          Filtered.rank (parabolicSpace V.label H)
            (lieSpace (rational_pointGroup V.weight V.label H hH.basis)) = V.data.a Z ∧
          (V.transportedFrame (γ y)).val ∈ orbitFrames V.label (realIdentityGroup (pointGroup V.weight V.label H)) H := by
  classical
  choose S R b hR hS using fun D : C => D.val.exists_sector hs hM x
  have ht (y : X) : ∃ D : C, y ∈ D.val.covered := by
    obtain ⟨D,hD,hy⟩ := hC y
    exact ⟨⟨D,hD⟩,hy⟩
  choose t ht using ht
  choose p z γ hγ hz he using fun y => hS (t y) y (ht y)
  refine ⟨γ,fun c => ?_⟩
  choose m hm h using fun D => V.sector_sample hs (S D) (hR D) (show (0:ℝ) < 1 by norm_num) c
  obtain ⟨d,hd⟩ := Finite.exists_le m
  refine ⟨d,(hm (t x)).trans_le (hd (t x)),?_⟩
  filter_upwards [eventually_ge_atTop 1,eventually_all.mpr h,
    eventually_all.mpr (fun D => eventually_ge_atTop (b D))] with u hu hh hb Z y hy hZ
  obtain ⟨H,hH,ht,hr,ho⟩ := hh (t y) Z y (γ y) (p y) (z y) (hγ y) (hz y) (he y u (hb _)) hy hZ
  exact ⟨H,hH,ht.trans (pow_le_pow_right₀ hu (hd _)),hr,ho⟩

include hs hM in
theorem exists_bounded_path_samples {T : Type} [TopologicalSpace T] [CompactSpace T] {f : X → T}
    (ht : ∀ t, Nonempty (M.BoundaryCoordinates f t)) (x : X) :
    ∃ (γ : ∀ y, Path (M.point y) (M.point x)) (c d : ℕ), 0 < d ∧
      ∀ᶠ u : ℕ in atTop, ∀ Z ∈ M.chartBounded u, V.intrinsicHeight Z ≤ u →
        ∃ (y : X) (H : Mat r) (hH : Polarized V.weight V.label (V.Q x) H),
          M.SeparatedTests Z u ((u:ℝ)^c) y ∧ pointBasisHeight V.weight V.label H ≤ u^d ∧
          Filtered.rank (parabolicSpace V.label H)
            (lieSpace (rational_pointGroup V.weight V.label H hH.basis)) = V.data.a Z ∧
          (V.transportedFrame (γ y)).val ∈ orbitFrames V.label (realIdentityGroup (pointGroup V.weight V.label H)) H := by
  obtain ⟨C,hC⟩ := ProjectiveModel.exists_boundary_cover ht
  obtain ⟨γ,hγ⟩ := V.uniform_reference_of_boundary hs hM x C hC
  obtain ⟨c,hc⟩ := hM.exists_separated_tests
  obtain ⟨d,hd,hh⟩ := hγ c
  refine ⟨γ,c,d,hd,?_⟩
  filter_upwards [hc,hh] with u hc hh Z hZ hi
  obtain ⟨y,hy⟩ := hc Z hZ
  obtain ⟨H,hH,ht⟩ := hh Z y hy hi
  exact ⟨y,H,hH,hy,ht⟩

end
end ZilberPink.Coordinates.Variation
