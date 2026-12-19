import ZilberPink.ShortBandReadPath
import ZilberPink.LevelReturnAllTranslations

/-!
# Arithmetic return packets for enlarged geometric monodromy bands
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic

open Set Function Module Filter RiemannCover Trace GaloisPacket
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)
open LevelReturn Precision Locus Separation Metric SheetReturns DiskMoments DiskMoments.FieldCover

local instance : PathConnectedSpace G.planeModel.Ω := M.pathConnected_points

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → Vec (n+1)} (N : MaximalSystem I u y)

include hG hx in
theorem curve_band_packets (hs : M.Smooth) (hy : ∀ᶠ a in (I : Filter ℕ), y a ∈ G.planeModel.F.affine)
    (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop) (hm : ∀ i, Moderate I u g (fun a => y a i))
    (hg : Gap I u g y) (hn : ¬ RealSampling.Small I u y) :
    dimension N.s = 1 ∧
      ∃ j : Fin (dimension N.s) ↪ Fin (n+1), IndependentResidue I u g (fun a => y a ∘ j) ∧
        ∀ κ > g, ∃ ε η δ : ℝ, 0 < ε ∧ 0 < η ∧ 0 < δ ∧ ∀ᶠ a in (I : Filter ℕ),
          Nonempty (N.FineSheet a j (fineRadius u κ a)) ∧
          ∀ (r : ℕ) (V : Variation M r) (d m : ℕ), ((m+1)*ShortBand.exponent r d : ℕ)*Real.log 2 ≤ η*Real.log (u a) →
            ∀ S : (DyadicOrbit.MatrixRows.action (V.dyadicMatrices hs x) d).Translates,
            ∃ (L : V.BandLevel hs x S m) (K : hG.KernelAt hx L.ρ) (J : CoeffField) (_ : NumberField J),
              Gaussian.field ≤ J ∧ K.field ≤ J ∧ (finrank ℚ J:ℝ) ≤ fineScale u δ a ∧
              ∀ F : N.FineSheet a j (fineRadius u κ a),
                let U := ball (y a ∘ j) (fineRadius u κ a)
                ∃ hv : MapsTo F.lift U K.cover.base,
                  ∀ (p : DiskObstruction.ZPoly (dimension N.s)), p ≠ 0 → ∀ i : F.labels K.cover hv,
                    K.AllTranslations F hv i J (U ∩ principal p) (fineScale u ε a) ((fineScale u κ a)^(1-ε)) := by
  obtain ⟨hd,j,hj,h⟩ := hG.curve_translations hx N hy hu hm hg hn
  refine ⟨hd,j,hj,fun κ hk => ?_⟩
  obtain ⟨ε,η,δ,he,hh,hd,h⟩ := h κ hk
  refine ⟨ε,η,δ,he,hh,hd,?_⟩
  filter_upwards [h,hu.2.eventually (eventually_ge_atTop 1)] with a h hu
  refine ⟨h.1,fun r V d m hsize S => ?_⟩
  obtain ⟨L⟩ := V.exists_bandLevel hs x S m
  exact ⟨L,h.2 L.H L.ρ L.continuous ((Nat.cast_le.mpr L.size).trans (ShortBand.cost_le hu hsize))⟩

end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic
