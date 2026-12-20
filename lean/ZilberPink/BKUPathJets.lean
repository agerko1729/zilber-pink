import ZilberPink.BKUPathSamples
import ZilberPink.PointMotionEscape

/-!
# Escaping samples in preselected markings

The metric in these markings is bounded unconditionally.
Agreement of the comparison flag with that marking and the
jet test are still hypotheses.
-/

namespace ZilberPink.Coordinates.AffinePrincipal

open Set Filter PunctureChain PrimeChart MvPolynomial Precision Separation Tensor
open scoped Topology
noncomputable section

variable {d r : ℕ} {p : Pol d} {hp : p ≠ 0}

variable {V : Variation (obj p hp).M r} {x : (obj p hp).X} {γ : PathChoice x}
    {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {Z : ℕ → Subvariety (obj p hp).X}

/-- Only agreement of the polynomial flag with the actual period at
the displaced sample is required. -/
def UsesMarking (γ : PathChoice x) (E : V.SectorJetData I u g Z) : Prop :=
  ∀ᶠ a in (I : Filter ℕ), (frameValue E.S (E.x a)).det ≠ 0 ∧
    ∀ j, step V.label (frameValue E.S (E.x a)) j = step V.label (V.transportedFrame (γ (E.y a))).val j

theorem ControlledPaths.markedMetric (hγ : ControlledPaths V γ) (ha : ArithmeticProjection.Algebraic p)
    (hu : Tendsto u (I : Filter ℕ) atTop) {E : V.SectorJetData I u g Z} (he : UsesMarking γ E) :
    ∃ m, E.MarkedMetric x m := by
  have hm (i) : Moderate I u g (fun a => (obj p hp).M.chart E.j (E.y a) i) := by
    apply (E.sample.point (E.idx i)).congr
    exact E.coords.mono fun a h => (congrFun h i).symm
  obtain ⟨m,hm⟩ := hγ.diagonal ha hu E.base hm
  exact ⟨m,(hm.and he).mono fun a h => ⟨γ (E.y a),h.1,h.2⟩⟩

def ChosenJets (V : Variation (obj p hp).M r) (γ : PathChoice x) (I : Ultrafilter ℕ)
    (Z : ℕ → Subvariety (obj p hp).X) (c : ℕ) (b : ℕ → (obj p hp).X) : Prop :=
  let M := (obj p hp).M
  ∃ (u : ℕ → ℕ) (g : ℝ) (k : ℕ), 0 ≤ g ∧ (∀ a, M.chartCost (Z a) ≤ u a) ∧
    (∀ᶠ a in (I : Filter ℕ), u a ≤ (M.chartCost (Z a))^k) ∧
    ∃ E : V.SectorJetData I u g Z, E.Tested ∧ UsesMarking γ E ∧
      (∀ᶠ a in (I : Filter ℕ), M.rep (b a) E.j ≠ 0) ∧
      ∀ i, Negligible I (M.chartCost ∘ Z) c (fun a => M.chart E.j (b a) i - M.chart E.j (E.y a) i)

theorem ControlledPaths.displacedJets (hγ : ControlledPaths V γ) (ha : ArithmeticProjection.Algebraic p)
    (hu : Tendsto ((obj p hp).M.chartCost ∘ Z) (I : Filter ℕ) atTop)
    {c : ℕ} {b : ℕ → (obj p hp).X} (h : ChosenJets V γ I Z c b) : V.HasDisplacedJets I Z c b := by
  obtain ⟨u,g,k,hg,hc,hd,E,hj,he,hb,hh⟩ := h
  obtain ⟨m,hm⟩ := hγ.markedMetric ha (tendsto_atTop_mono hc hu) he
  exact ⟨u,g,k,hg,hc,hd,E,hj,⟨x,m,hm⟩,hb,hh⟩

/-- No sector, metric or generic volume hypothesis. -/
def ChosenEscapeTest (V : Variation (obj p hp).M r) (γ : PathChoice x) (A : Set (obj p hp).X) : Prop :=
  let B := obj p hp
  ∀ (Z : ℕ → Subvariety B.X), (∀ a, Z a ∈ optima V.data.e (B.M.arithmeticInside A)) →
    (∀ a, a+2 ≤ B.M.chartCost (Z a)) →
    ∀ (I : Ultrafilter ℕ), (I : Filter ℕ) ≤ atTop → ∀ (c : ℕ) (b : ℕ → B.X),
      (∀ᶠ a in (I : Filter ℕ),
        B.M.SeparatedSheet (Z a) (B.M.chartCost (Z a)) (B.M.chartCost (Z a)^c) (b a) ∧
        B.M.SeparatedTests (Z a) (V.bandScale (Z a)) ((V.bandScale (Z a):ℝ)^c) (b a)) →
      ∀ y ∉ range B.regular_intoAmbient.onPoints,
        Tendsto (B.regular_intoAmbient.onPoints ∘ B.M.point ∘ b) (I : Filter ℕ) (𝓝 y) →
          ChosenJets V γ I Z c b

theorem ControlledPaths.motionEscapeTest (hγ : ControlledPaths V γ) (ha : ArithmeticProjection.Algebraic p)
    {A : Set (obj p hp).X} (he : ChosenEscapeTest V γ A) : (obj p hp).MotionEscapeTest V A := by
  intro Z hz hc I hi c b hb y hy ht
  have hu : Tendsto ((obj p hp).M.chartCost ∘ Z) (I : Filter ℕ) atTop :=
    tendsto_atTop_mono (fun a => (Nat.le_add_right a 2).trans (hc a)) (tendsto_id.mono_left hi)
  exact Or.inr (hγ.displacedJets ha hu (he Z hz hc I hi c b hb y hy ht))

/-- In the presence of point witnesses, the old test excludes every
escaping sequence in the premise. The reverse implication uses this
contradiction and does not construct jets in arbitrary markings. -/
theorem ControlledPaths.motionEscapeTest_iff (hγ : ControlledPaths V γ) (ha : ArithmeticProjection.Algebraic p)
    {A : Set (obj p hp).X} (hA : Chow.DefinedOverAlgebraics (obj p hp).M.chow A)
    (hw : V.HasPointHeightWitnesses A) :
    (obj p hp).MotionEscapeTest V A ↔ ChosenEscapeTest V γ A := by
  refine ⟨fun h => ?_,hγ.motionEscapeTest ha⟩
  unfold ChosenEscapeTest
  dsimp only
  intro Z hz hc I hi c b hb y hy ht
  have hB := stable p ha hp
  have he := h.sheetEscape hB hw Z hz hc I hi c b hb y hy ht
  exact False.elim (he.elim (V.no_sectorJets_of_optimal (obj p hp).smooth hB hA hi hz hc)
    (V.no_chartSectorJets_of_optimal (obj p hp).smooth hB hA hw hi hz hc))

end
end ZilberPink.Coordinates.AffinePrincipal
