import ZilberPink.ArithmeticComparison
import ZilberPink.PatchSource

/-!
# Ordinary comparison from local arithmetic data

The representative condition is separate from the equations of
the connection. It is imposed only near the initial point, above
points of the source generic in the arithmetic envelope.
-/

namespace ZilberPink.Coordinates.Variation

open Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r s : ℕ} {M : ProjectiveModel X n} {V : Variation M r} {x : X}
    {L : M.ImmersedPlot (whole X) x s} (hM : M.StableOverAlgebraics)
    (Z : Subvariety X)

namespace ArithmeticPatch

variable (D : V.ArithmeticPatch L)

/-- Above a nearby source point generic in the arithmetic envelope,
take any eligible regular chart of the frame tuple. Each neighborhood
of the origin must contain a representative in the identity fiber
carrying the local group and Lie bounds. The origin itself is allowed. -/
def HasRepresentatives : Prop :=
  ∀ᶠ w in 𝓝 (M.chart L.j x), ∀ (h : D.Shift (L.q w)) (hq : AnalyticAt ℂ L.q w),
    let b := D.frameChart h hq
    b.base 0 ∈ (Z : Set X) → M.chart L.j (b.base 0) = w →
    ∀ (he : M.arithmeticClosure {b.base 0} = (hM.envelope Z : Set X))
      (d : ℕ) (C : Specialization.Chart (D.lift w) d) (hp : b.RegularProjection C),
      C.Regular → (0 : Vec d) ∈ closure {v | (b.restrict C hp he).Representative v}

/-- A single chart can satisfy all the local requirements at once. -/
theorem exists_chart_with_representatives (T : M.ImmersedPlot Z x (Order.height Z).toNat)
    (hr : D.HasRepresentatives hM Z) :
    ∃ (w : Vec n) (h : D.Shift (L.q w)) (hq : AnalyticAt ℂ L.q w),
      let b := D.frameChart h hq
      ∃ (he : M.arithmeticClosure {b.base 0} = (hM.envelope Z : Set X))
        (d : ℕ) (C : Specialization.Chart (D.lift w) d) (hp : b.RegularProjection C),
          C.Regular ∧ Nonempty (b.Source Z) ∧
            (0 : Vec d) ∈ closure {v | (b.restrict C hp he).Representative v} := by
  let w := coords (L := L) T
  have hj : M.rep (T.g 0) L.j ≠ 0 := by
    rw [T.center]
    simpa only [L.center] using L.chart.self_of_nhds
  have hw : Tendsto w (𝓝 0) (𝓝 (M.chart L.j x)) := by
    simpa only [Function.comp_apply, T.center] using
      (T.plot.analytic_chart hj).continuousAt.tendsto
  obtain ⟨u, ⟨h, hq, hb, he, ⟨a⟩, hp⟩, hu, hru⟩ :=
    ((D.frequently_source T hM).and_eventually (T.lands.and (hw.eventually hr))).exists
  let b := D.frameChart h hq
  obtain ⟨d, C, hC⟩ := Specialization.exists_regular_chart (D.lift (w u))
  have hy : b.base 0 ∈ (Z : Set X) := hb.symm ▸ hu
  have hby : M.chart L.j (b.base 0) = w u := congrArg (M.chart L.j) hb
  have hrep := hru h hq hy hby he d C (hp d C) hC
  exact ⟨w u, h, hq, he, d, C, hp d C, hC, ⟨a⟩, hrep⟩

theorem ordinary (T : M.ImmersedPlot Z x (Order.height Z).toNat)
    (hs : V.ClosedTensorOrbits ∨ sdim (hM.envelope Z) ≤ 1)
    (hr : D.HasRepresentatives hM Z) :
    ∃ q : V.MarkedGraph (hM.envelope Z), q.OrdinaryInput Z := by
  obtain ⟨w, h, hq, he, d, C, hp, hC, ⟨a⟩, hrep⟩ := D.exists_chart_with_representatives hM Z T hr
  let b := D.frameChart h hq
  obtain ⟨H⟩ := D.comparison h hq C hC hp
  exact ⟨b.restrict C hp he, b.ordinaryInput_of_deRham C hM a he hC hp H hs hrep⟩

end ArithmeticPatch

/-- A base patch with the representative property on a nonempty
Zariski open of the source suffices. No hypothesis on the smoothness
or arithmeticity of the source is needed. -/
theorem ordinary_of_patches
    (hs : V.ClosedTensorOrbits ∨ sdim (hM.envelope Z) ≤ 1)
    {E : Set X} (hE : IsClosed E) (hZ : ¬ (Z : Set X) ⊆ E)
    (hD : ∀ x ∈ (Z : Set X), x ∉ E → ∃ (s : ℕ) (L : M.ImmersedPlot (whole X) x s)
      (D : V.ArithmeticPatch L), D.HasRepresentatives hM Z) :
    ∃ q : V.MarkedGraph (hM.envelope Z), q.OrdinaryInput Z := by
  obtain ⟨F, hF, hn, hi⟩ := M.generic_immersedPlot Z
  have hh : ¬ (Z : Set X) ⊆ E ∪ F := fun he =>
    ((isPreirreducible_iff_isClosed_union_isClosed.mp Z.isIrreducible.2) E F hE hF he).elim hZ hn
  obtain ⟨x, hx, he⟩ := Set.not_subset.mp hh
  obtain ⟨T⟩ := hi x hx fun hf => he (Or.inr hf)
  obtain ⟨_, _, D, hd⟩ := hD x hx fun he' => he (Or.inl he')
  exact D.ordinary hM Z T hs hd

/-- The first half of §8.2 for an optimum on a fixed arithmetic
input. The conclusion uses the original projective coordinates. -/
theorem optimum_defined_of_patches (hm : M.Smooth) {A : Set X}
    (hA : Chow.DefinedOverAlgebraics M.chow A) (hz : Z ∈ optima V.data.e (inside A))
    (hs : V.ClosedTensorOrbits ∨ sdim (hM.envelope Z) ≤ 1)
    {E : Set X} (hE : IsClosed E) (hZ : ¬ (Z : Set X) ⊆ E)
    (hD : ∀ x ∈ (Z : Set X), x ∉ E → ∃ (s : ℕ) (L : M.ImmersedPlot (whole X) x s)
      (D : V.ArithmeticPatch L), D.HasRepresentatives hM Z) :
    Chow.DefinedOverAlgebraics M.chow (Z : Set X) := by
  obtain ⟨q, hq⟩ := ordinary_of_patches hM Z hs hE hZ hD
  obtain ⟨P⟩ := q.ordinary hm.2 hM hq
  exact V.optimum_defined_of_germ hM hm.1 hA hz P

/-- For an arithmetic input all of whose components have
dimension at most one, the representative condition on patches
suffices. There is no global tensor-algebraicity premise. -/
theorem optimum_defined_of_patches_curve (hm : M.Smooth) {A : Set X}
    (hA : Chow.DefinedOverAlgebraics M.chow A) (hz : Z ∈ optima V.data.e (inside A))
    (hd : ∀ C ∈ maximalMembers (inside A), sdim C ≤ 1)
    {E : Set X} (hE : IsClosed E) (hZ : ¬ (Z : Set X) ⊆ E)
    (hD : ∀ x ∈ (Z : Set X), x ∉ E → ∃ (s : ℕ) (L : M.ImmersedPlot (whole X) x s)
      (D : V.ArithmeticPatch L), D.HasRepresentatives hM Z) :
    Chow.DefinedOverAlgebraics M.chow (Z : Set X) := by
  have hY : hM.envelope Z ∈ inside A := M.arithmeticClosure_minimal hA hz.1
  have inc := sdim_strictMono hm.1
  obtain ⟨C, hC, he⟩ := exists_maximal_above sdim (inside A) (sdim (whole X))
    (fun Y _ => inc.monotone (le_whole Y)) (fun _ _ _ _ hp => inc hp) hY
  exact optimum_defined_of_patches hM Z hm hA hz (Or.inr ((inc.monotone he).trans (hd C hC)))
    hE hZ hD

end ZilberPink.Coordinates.Variation
