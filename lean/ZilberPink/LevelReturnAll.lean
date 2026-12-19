import ZilberPink.LevelReturnDyadic
import ZilberPink.LevelReturnLabels
import ZilberPink.LevelReturnPoints
import ZilberPink.LevelReturnRestriction

/-!
# Fine packets on every monodromy sheet of an arithmetic curve

When the moving tuple consists of the curve coordinates and has
no subpower arithmetic cost, the branch is nonconstant. Its
local equations then propagate over the connected kernel cover.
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
theorem curve_all_sheets (hy : ∀ᶠ a in (I : Filter ℕ), y a ∈ G.planeModel.F.affine)
    (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop) (hm : ∀ i, Moderate I u g (fun a => y a i))
    (hg : Gap I u g y) (hn : ¬ RealSampling.Small I u y) :
    dimension N.s = 1 ∧
      ∃ j : Fin (dimension N.s) ↪ Fin (n+1), IndependentResidue I u g (fun a => y a ∘ j) ∧
        ∀ κ > g, ∃ ε η δ : ℝ, 0 < ε ∧ 0 < η ∧ 0 < δ ∧ ∀ᶠ a in (I : Filter ℕ),
          Nonempty (N.FineSheet a j (fineRadius u κ a)) ∧
          ∀ (H : Type) [Group H] [Finite H] [TopologicalSpace H] [DiscreteTopology H]
            (ρ : M.LoopCompletion x →* H), Continuous ρ → (Nat.card ρ.range:ℝ) ≤ fineScale u η a →
            ∃ (K : hG.KernelAt hx ρ) (J : CoeffField) (_ : NumberField J),
              Gaussian.field ≤ J ∧ K.field ≤ J ∧ (finrank ℚ J:ℝ) ≤ fineScale u δ a ∧
              ∀ F : N.FineSheet a j (fineRadius u κ a),
                let U := ball (y a ∘ j) (fineRadius u κ a)
                ∃ hv : MapsTo F.lift U K.cover.base,
                  ∀ (p : DiskObstruction.ZPoly (dimension N.s)), p ≠ 0 → ∀ i : F.labels K.cover hv,
                    F.DiskSaving J (F.sheets K.cover hv) K.L.coordinates (U ∩ principal p)
                      1 (fineScale u ε a) ((fineScale u κ a)^(1-ε)) i := by
  have hd := hG.dimension_of_isolated_curve hx N id hu.2 hy N.isolatedUnder_id
  have hpos : 0 < dimension N.s := Nat.pos_of_ne_zero (mt (N.dimension_zero_iff_small hu.2).mp hn)
  obtain ⟨f,j,hj,h⟩ := hG.curve_fine_packets hx N id hy hu hm hg (.inl hd)
  refine ⟨by omega,j,hj,fun κ hk => ?_⟩
  obtain ⟨ε,η,δ,he,hh,hd,h⟩ := h κ hk
  refine ⟨ε,η,δ,he,hh,hd,?_⟩
  filter_upwards [h] with a h
  refine ⟨h.1,?_⟩
  intro H _ _ _ _ ρ hc hdeg
  obtain ⟨K,J,hJ,h₁,h₂,h₃,hv,h⟩ := h.2 H ρ hc hdeg
  letI := hJ
  refine ⟨K,J,hJ,h₁,h₂,h₃,fun F => ?_⟩
  obtain ⟨hb,_,hs⟩ := h F
  have hc : MapsTo F.lift (ball (y a ∘ j) (fineRadius u κ a)) K.cover.base := fun _ h => hv (hb h)
  haveI : PathConnectedSpace (Model.of K.L.A.joint).Ω := K.L.path
  refine ⟨hc,fun p hp i => ?_⟩
  let k := F.liftLabel K.cover hv hb hc i
  have hl := F.arithmeticLabels_curve (Model.of K.L.A.joint) K.cover hv hb rfl hpos J k
  have hs := F.saving_every_label hb hl (hs p hp k)
  exact F.project_saving K.cover hv hb hc (Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _) i hs

end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic
