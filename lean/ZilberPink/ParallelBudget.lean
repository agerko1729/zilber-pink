import ZilberPink.LevelReturnAllTranslations

/-!
# Reading a prescribed curve kernel with a component budget
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic

open Set Function Module Filter RiemannCover Trace GaloisPacket
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} (hG : G.Arithmetic) {x : X} (hx : M.AlgebraicPoint x)

open LevelReturn Precision Locus Separation Metric SheetReturns DiskMoments DiskMoments.FieldCover

namespace KernelAt
variable {hG hx} {H : Type} [Group H] [Finite H] {ρ : M.LoopCompletion x →* H} (K : hG.KernelAt hx ρ)
local instance : PathConnectedSpace G.planeModel.Ω := M.pathConnected_points

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {a : ℕ} {y : ℕ → Vec (n+1)} {N : MaximalSystem I u y}
    {j : Fin (dimension N.s) ↪ Fin (n+1)} {κ ε δ γ : ℝ} {J : CoeffField} [NumberField J]

theorem translations_of_budget (hd : dimension N.s = 1) (hk : 1 ≤ u a) (he : 0 < ε) (hγ : γ ≤ κ*(ε/2))
    (h : N.ComponentBudget a j κ ε δ) (hJ : K.field ≤ J) (hg : Gaussian.field ≤ J)
    (hcost : (finrank ℚ J:ℝ) ≤ fineScale u δ a) (hb : (Nat.card ρ.range:ℝ) ≤ fineScale u γ a)
    {V : Set (Vec (n+1))} (hV : V ⊆ K.cover.base) (hl : V ⊆ PrimeChart.locus (N.prime a))
    (hv : ArithmeticPiece J V) (ho : IsPreconnected V) (hr : ∀ w ∈ V, ∃ d, ComplexGerms.RegularAt V w d)
    (F : N.FineSheet a j (fineRadius u κ a)) (hm : MapsTo F.lift (ball (y a ∘ j) (fineRadius u κ a)) V) :
    let U := ball (y a ∘ j) (fineRadius u κ a)
    ∃ hc : MapsTo F.lift U K.cover.base,
      ∀ (p : DiskObstruction.ZPoly (dimension N.s)), p ≠ 0 → ∀ i : F.labels K.cover hc,
        K.AllTranslations F hc i J (U ∩ principal p) (fineScale u (ε/2) a) ((fineScale u κ a)^(1-ε/2)) := by
  have hw : MapsTo (fun w => w ∘ id) V K.cover.base := hV
  let C := K.cover.pullCoords hw
  have ht : ArithmeticPiece J C.total := CoordinateCover.arithmetic_pullCoords hv (K.arithmetic_cover.enlarge hJ) id
  haveI : PreconnectedSpace C.base := isPreconnected_iff_preconnectedSpace.mp ho
  haveI : PathConnectedSpace (Model.of K.L.A.joint).Ω := K.L.path
  let U := ball (y a ∘ j) (fineRadius u κ a)
  have hm' : MapsTo F.lift U C.base := hm
  have hc : MapsTo F.lift U K.cover.base := fun _ h => hV (hm h)
  refine ⟨hc,fun p hp i => ?_⟩
  let k := F.liftLabel K.cover hw hm' hc i
  have hs := h.2 F _ J hg hcost _ _ C hm' ht hr hl p hp k (.inl hd.le)
  have h' := F.absorb_level hm' hk he hγ hb hs
  have hlabels := F.arithmeticLabels_curve (Model.of K.L.A.joint) K.cover hw hm' rfl (by omega) J k
  apply K.allTranslations F hc i hJ
  exact F.project_saving K.cover hw hm' hc (Real.rpow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _) i
    (F.saving_every_label hm' hlabels h')

end KernelAt
end
end ZilberPink.Coordinates.ProjectiveModel.CurveProjection.Arithmetic
