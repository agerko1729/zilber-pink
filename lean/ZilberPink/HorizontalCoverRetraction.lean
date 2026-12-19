import ZilberPink.HorizontalCoverSpread
import ZilberPink.HorizontalCoverGroup
import ZilberPink.InjectivePlotLift
import ZilberPink.DeckPeriod
import ZilberPink.InducedDeck
import ZilberPink.SpreadIsometry

/-!
# Retractions lifting holomorphic plots on based path covers

Such a retraction extends all integral systems and all
their polarized horizontal filtrations to a finite-index
subgroup containing the geometric group.
-/

namespace ZilberPink.Coordinates

open Function Set PathCover Arithmetic
noncomputable section

variable {A B : ModelObj} {z : A.X}

structure FaithfulSpread.DeckRetraction (D : FaithfulSpread A z) where
  H : Subgroup D.total
  finite : H.FiniteIndex
  contains : D.geometric ≤ H
  π : H →* A.M.Loops z
  left : ∀ (g : H) a, g.val = D.toPointedSpread.fiberLoops a → π g = a
  F : C(D.S.Universal (D.i z), A.Universal z)
  retracts : ∀ p, F (imagePath D.regular_i.onPoints p) = p
  equivariant : ∀ (g : H) p, F (deck g.val p) = deck (π g) (F p)
  plots : ∀ {d : ℕ} (f : Vec d → D.S.X) (g : Vec d → D.S.Universal (D.i z)), D.S.M.Plot f →
    ContinuousAt g 0 → (∀ t, (g t).proj = D.S.M.point (f t)) → A.M.Plot (fun t => A.M.value (F (g t)).proj)

theorem ModelObj.exists_cover_retraction (A B : ModelObj) {f : A.X → B.X}
    (hf : A.M.RegularInCharts B.M f) (hb : B.M.StableOverAlgebraics)
    (hc : IsCoveringMap hf.onPoints) (z : A.X) (hfin : (f ⁻¹' {f z}).Finite) :
    ∃ D : FaithfulSpread A z, Nonempty D.DeckRetraction := by
  obtain ⟨D,k,hk,he⟩ := A.spreadsMap_of_cover B hf hb hc z
  have he' : hk.onPoints.comp D.regular_i.onPoints = hf.onPoints :=
    ContinuousMap.ext fun y => congrArg B.M.point (congrFun he (A.M.value y))
  have hfin' : ((hk.onPoints.comp D.regular_i.onPoints) ⁻¹'
      {(hk.onPoints.comp D.regular_i.onPoints) (A.M.point z)}).Finite := by rw [he']; exact hfin
  obtain ⟨R⟩ := exists_coverPull D.regular_i.onPoints hk.onPoints (A.M.point z) (he'.symm ▸ hc)
    hfin' (TraceBound.base_hasBasis A.smooth) (TraceBound.base_hasBasis B.smooth)
  have hh : D.geometric ≤ R.H := D.exact_loops.symm.le.trans R.contains
  refine ⟨D,⟨⟨R.H,R.finite,hh,R.π,R.left,R.F,R.retracts,R.equivariant,?_⟩⟩⟩
  intro d u g hu hg heq
  let v := fun t => A.M.value (R.F (g t)).proj
  have ht : ContinuousAt (A.M.point ∘ v) 0 := (continuous_proj.comp R.F.continuous).continuousAt.comp hg
  have hv : f ∘ v = k ∘ u := by
    funext t
    have h := R.commutes (g t)
    rw [heq] at h
    exact (congrFun he (v t)).symm.trans (congrArg B.M.value h)
  have hp : B.M.Plot (f ∘ v) := hv.symm ▸ hk.preservesPlots hu
  obtain ⟨U,hU,hi⟩ := isLocallyInjective_iff_nhds.mp hc.isLocalHomeomorph.isLocallyInjective (A.M.point (v 0))
  exact hf.plot_of_injective_lift ht hp hU hi

namespace FaithfulSpread.DeckRetraction

variable {D : FaithfulSpread A z} (R : D.DeckRetraction) {r : ℕ} (V : Variation A.M r)

def flags : DeckFiltration D.S (D.i z) V.weight V.label (V.Q z) where
  H := (V.deckFiltration z).H ∘ R.F
  polarized _ := (V.deckFiltration z).polarized _
  horizontal f g hf hg he :=
    (V.deckFiltration z).horizontal _ (R.F ∘ g) (R.plots f g hf hg he)
      (R.F.continuous.continuousAt.comp hg) (fun _ => rfl)

theorem on_fiber (p : A.Universal z) :
    (R.flags V).H (imagePath D.regular_i.onPoints p) = (V.deckFiltration z).H p :=
  congrArg (V.deckFiltration z).H (R.retracts p)

def ρ := (matrices (z := z) V ℚ).comp R.π

theorem restricts (a : D.geometric.subgroupOf R.H) : R.ρ V a.val = insideRep (D.rational V) R.H a := by
  let t := D.splitExact.kernelEquiv.symm (insideMap R.H a)
  have he : a.val.val = D.toPointedSpread.fiberLoops t :=
    (congrArg Subtype.val (D.splitExact.kernelEquiv.apply_symm_apply (insideMap R.H a))).symm
  exact congrArg (matrices V ℚ) (R.left a.val t he)

theorem stabilizes : R.H ≤ traceStabilizer (matrixTrace (D.rational V)) :=
  insideRep_stable _ _ R.contains (matrixRep (R.ρ V)) (fun a => congrArg Matrix.mulVecLin (R.restricts V a))

include R in
theorem finite_trace : D.FiniteTraceOrbit V :=
  (D.finite_iff_rational _).mpr (traceOrbit_finite_of_le R.finite (R.stabilizes V))

theorem rationalAction : (R.flags V).RationalAction (R.ρ V) := by
  intro g
  have hm : ((R.ρ V) g).map (algebraMap ℚ ℂ) = (V.integerPiMatrices z (R.π g)).map (Int.castRingHom ℂ) := by
    ext i j
    exact map_intCast (algebraMap ℚ ℂ) _
  rw [hm]
  obtain ⟨hi,he⟩ := V.deckFiltration_action z (R.π g)
  refine ⟨hi,fun x p => ?_⟩
  change _ '' piece _ ((V.deckFiltration z).H (R.F (deck g.val x))) p = _
  rw [R.equivariant]
  exact he _ p

end FaithfulSpread.DeckRetraction
end
end ZilberPink.Coordinates
