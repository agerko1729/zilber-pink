import ZilberPink.ArithmeticFrameChart
import ZilberPink.ArithmeticPlot
import ZilberPink.CurveSheet
import ZilberPink.GenericGraphPoint
import ZilberPink.RegularConnection

/-!
# Ordinary comparison in ambient frame coordinates

The source graph lies on the identity fiber and its projection
is immersed. Relations persist on this graph at a very general
point. We restrict to a local chart of the arithmetic locus of
the frame tuple and recover the source graph inside that chart.
The representative hypothesis and arithmetic regularity of the
period data are substantive inputs.
-/

namespace ZilberPink.Coordinates.Variation

/-- At an arithmetic-generic center we can use the global
tensor property, or one-variable analyticity on a curve. -/
theorem markedDescentInput_of_orbits_or_curve {X : Type} [TopologicalSpace X]
    [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {Y : Subvariety X} {i x : X} (hM : M.StableOverAlgebraics)
    (he : M.arithmeticClosure {x} = (Y : Set X)) (hi : x ∈ V.patch i)
    (hs : V.ClosedTensorOrbits ∨ sdim Y ≤ 1) : V.MarkedDescentInput Y i x :=
  hs.imp_right (V.sheets_of_curve_envelope hM he hi)

end ZilberPink.Coordinates.Variation

namespace ZilberPink.Coordinates.Variation.FrameChart

open Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r m d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : Vec m} (b : V.FrameChart x) (C : Specialization.Chart x d)
    {Z Y : Subvariety X}

/-- An immersed analytic source in the identity fiber, at a
point generic for the algebraic relations of its frame tuple. -/
structure Source (Z : Subvariety X) where
  σ : Vec (Order.height Z).toNat → Vec m
  analytic : AnalyticAt ℂ σ 0
  center : σ 0 = x
  generic : AlgebraicRelationsPersist σ
  identity : ∀ᶠ t in 𝓝 0, b.θ (σ t) = 1
  lands : ∀ᶠ t in 𝓝 0, b.base (b.π (σ t)) ∈ (Z : Set X)
  immersed : Function.Injective (fderiv ℂ (b.π ∘ σ) 0)

theorem source_lift (σ : b.Source Z) :
    ∃ u : Vec (Order.height Z).toNat → Vec d,
      AnalyticAt ℂ u 0 ∧ u 0 = 0 ∧ (∀ᶠ v in 𝓝 0, b.θ (C.g (u v)) = 1) ∧
        (∀ᶠ v in 𝓝 0, b.base (b.π (C.g (u v))) ∈ (Z : Set X)) ∧
        Function.Injective (fderiv ℂ ((b.π ∘ C.g) ∘ u) 0) := by
  obtain ⟨u, ha, h₀, he⟩ := C.factor σ.analytic σ.center σ.generic
  change ∀ᶠ t in 𝓝 0, C.g (u t) = σ.σ t at he
  refine ⟨u, ha, h₀, ?_, ?_, ?_⟩
  · filter_upwards [he, σ.identity] with t ht hm
    rwa [ht]
  · filter_upwards [he, σ.lands] with t ht hm
    rwa [ht]
  · have hv : (b.π ∘ C.g) ∘ u =ᶠ[𝓝 0] b.π ∘ σ.σ := he.mono (fun _ h => congrArg b.π h)
    rw [hv.fderiv_eq]
    exact σ.immersed

/-- Regularity of the moving flag frame in the arithmetic coordinates. -/
def RegularFlag : Prop :=
  ∀ i j, RegularOverAlgebraics C.g
    (fun t => ((b.θ (C.g t))⁻¹ * b.S (b.π (C.g t))) i j)

variable [IrreducibleSpace X]

theorem ordinaryInput (hM : M.StableOverAlgebraics) (σ : b.Source Z)
    (he : M.arithmeticClosure {b.base 0} = (Y : Set X)) (hc : C.Regular)
    (hp : b.RegularProjection C) (hf : b.RegularFlag C) (hm : b.RegularConnection C)
    (hs : V.ClosedTensorOrbits ∨ sdim Y ≤ 1)
    (hr : (0 : Vec d) ∈ closure {v | (b.restrict C hp he).Representative v}) :
    (b.restrict C hp he).OrdinaryInput Z := by
  have hx : b.base 0 ∈ (Z : Set X) := by
    simpa only [σ.center, b.π₀] using σ.lands.self_of_nhds
  exact (b.restrict C hp he).ordinaryInput_of_identity_fiber hM hx he
    (relationsPersist_of_regular C.relations hf) (b.relationsPersist C hc hm)
    (b.source_lift C σ) (V.markedDescentInput_of_orbits_or_curve hM he b.mem hs) hr

/-- Once the regularity and representative hypotheses are
available for the arithmetic charts, the existence of a chart
with regular Jacobian is automatic. -/
theorem exists_ordinaryInput (hM : M.StableOverAlgebraics) (σ : b.Source Z)
    (he : M.arithmeticClosure {b.base 0} = (Y : Set X))
    (hs : V.ClosedTensorOrbits ∨ sdim Y ≤ 1)
    (h : ∀ (d : ℕ) (C : Specialization.Chart x d), C.Regular →
      ∃ hp : b.RegularProjection C, b.RegularFlag C ∧ b.RegularConnection C ∧
        (0 : Vec d) ∈ closure {v | (b.restrict C hp he).Representative v}) :
    ∃ q : V.MarkedGraph Y, q.OrdinaryInput Z := by
  obtain ⟨d, P, hP⟩ := Specialization.exists_regular_chart x
  obtain ⟨hp, hf, hm, hr⟩ := h d P hP
  exact ⟨b.restrict P hp he, b.ordinaryInput P hM σ he hP hp hf hm hs hr⟩

end ZilberPink.Coordinates.Variation.FrameChart
