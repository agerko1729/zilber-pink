import ZilberPink.LevelReturnSimultaneous

/-!
# All finite translations at the same algebraic point of an arithmetic curve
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
theorem curve_translations (hy : ∀ᶠ a in (I : Filter ℕ), y a ∈ G.planeModel.F.affine)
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
                    K.AllTranslations F hv i J (U ∩ principal p) (fineScale u ε a) ((fineScale u κ a)^(1-ε)) := by
  obtain ⟨hd,j,hj,h⟩ := hG.curve_all_sheets hx N hy hu hm hg hn
  refine ⟨hd,j,hj,fun κ hk => ?_⟩
  obtain ⟨ε,η,δ,he,hh,hd,h⟩ := h κ hk
  refine ⟨ε,η,δ,he,hh,hd,?_⟩
  filter_upwards [h] with a h
  refine ⟨h.1,?_⟩
  intro H _ _ _ _ ρ hc hdeg
  obtain ⟨K,J,hJ,h₁,h₂,h₃,h⟩ := h.2 H ρ hc hdeg
  refine ⟨K,J,hJ,h₁,h₂,h₃,fun F => ?_⟩
  obtain ⟨hv,hs⟩ := h F
  exact ⟨hv,fun p hp i => K.allTranslations F hv i h₂ (hs p hp i)⟩

end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic
