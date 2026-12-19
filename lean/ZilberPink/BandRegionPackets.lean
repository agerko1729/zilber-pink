import ZilberPink.BandRegionCenters
import ZilberPink.ShortBandCurve

/-!
# Unconditional strict returns in every prescribed low open curve region

The fine center is selected inside the specified path component
before the depth or representation is prescribed.
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic

open Set Function Module Filter RiemannCover Trace GaloisPacket
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)
open LevelReturn Precision Locus Separation Metric SheetReturns DiskMoments DiskMoments.FieldCover RealSampling

local instance : PathConnectedSpace G.planeModel.Ω := M.pathConnected_points

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {w : ℕ → Vec (n+1)} {Q : ℕ → Finset (JetRing ((n+1)+(n+1)))}

include hG hx in
theorem curve_region_packets (W : MaximalSystem I u w) (hu : Tendsto u (I : Filter ℕ) atTop)
    (hQ : LowHeightList I u Q) (hw : ∀ᶠ a in (I : Filter ℕ), w a ∈ G.planeModel.F.affine ∩ Locus.positive (Q a)) :
    ∃ (y : ℕ → Vec (n+1)) (N : MaximalSystem I u y) (c : ℕ → ℕ),
      (∀ k, Moderate I u 0 (fun a => y a k)) ∧ Gap I u 0 y ∧ Subpower I c u ∧ dimension N.s = 1 ∧
      ∃ j : Fin (dimension N.s) ↪ Fin (n+1), IndependentResidue I u 0 (fun a => y a ∘ j) ∧
        ∀ κ > (0:ℝ), ∃ ε η δ : ℝ, 0 < ε ∧ 0 < η ∧ 0 < δ ∧ ∀ᶠ a in (I : Filter ℕ),
          Nonempty (N.FineSheet a j (fineRadius u κ a)) ∧
          (∀ F : N.FineSheet a j (fineRadius u κ a),
            MapsTo F.lift (ball (y a ∘ j) (fineRadius u κ a)) (Accessible (G:=G) W a (Q a) (c a))) ∧
          ∀ (H : Type) [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H]
            (ρ : M.LoopCompletion x →* H), Continuous ρ → (Nat.card ρ.range:ℝ) ≤ fineScale u η a →
            ∃ (K : hG.KernelAt hx ρ) (J : CoeffField) (_ : NumberField J),
              Gaussian.field ≤ J ∧ K.field ≤ J ∧ (finrank ℚ J:ℝ) ≤ fineScale u δ a ∧
              ∀ F : N.FineSheet a j (fineRadius u κ a),
                let U := ball (y a ∘ j) (fineRadius u κ a)
                ∃ hv : MapsTo F.lift U K.cover.base,
                  ∀ (p : DiskObstruction.ZPoly (dimension N.s)), p ≠ 0 → ∀ i : F.labels K.cover hv,
                    K.AllTranslations F hv i J (U ∩ principal p) (fineScale u ε a) ((fineScale u κ a)^(1-ε)) := by
  obtain ⟨y,N,c,hm,hg,hn,hc,hy,hr⟩ := hG.exists_curve_centers hx W hu hQ hw
  obtain ⟨hd,j,hj,h⟩ := hG.curve_translations hx N hy ⟨le_rfl,hu⟩ hm hg hn
  refine ⟨y,N,c,hm,hg,hc,hd,j,hj,fun κ hk => ?_⟩
  obtain ⟨ε,η,δ,he,hh,hd,h⟩ := h κ hk
  refine ⟨ε,η,δ,he,hh,hd,?_⟩
  filter_upwards [h,hr κ hk] with a h hr
  exact ⟨h.1,hr j,h.2⟩

end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic
