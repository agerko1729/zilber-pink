import ZilberPink.FrameComparison
import ZilberPink.HorizontalConnection
import ZilberPink.RegularDerivative
import ZilberPink.RegularMatrix

/-!
# Arithmetic regularity in a horizontal marking

A common horizontal comparison takes the moving and flag frames
to their de Rham coordinates. It cancels from the relative flag.
Differentiation of the moving frame then expresses the marking
form in terms of regular de Rham data. The comparison itself
need only be holomorphic.
-/

namespace ZilberPink.Coordinates

open Filter
open scoped Topology

variable {m d r : ℕ}

/-- Local comparison with de Rham coordinates. Regularity is measured
on the ambient tuple `g`. The connection has one matrix for each
coordinate direction of the parameter space. -/
structure DeRhamComparison (g : Vec d → Vec m) (Ψ S : Vec d → Mat r) where
  c : Vec d → Mat r
  σ : Vec d → Mat r
  F : Vec d → Mat r
  Γ : Vec d → Fin d → Mat r
  analytic : ∀ i j, AnalyticAt ℂ (fun t => c t i j) 0
  invertible : (c 0).det ≠ 0
  moving : ∀ᶠ t in 𝓝 0, c t * Ψ t = σ t
  filtration : ∀ᶠ t in 𝓝 0, c t * S t = F t
  horizontal : ∀ᶠ t in 𝓝 0, ∀ k, derivativeAt c t (Pi.single k 1) = -(Γ t k * c t)
  frameRegular : ∀ i j, RegularOverAlgebraics g (fun t => σ t i j)
  flagRegular : ∀ i j, RegularOverAlgebraics g (fun t => F t i j)
  connectionRegular : ∀ k i j, RegularOverAlgebraics g (fun t => Γ t k i j)

namespace DeRhamComparison

variable {g : Vec d → Vec m} {Ψ S : Vec d → Mat r} (D : DeRhamComparison g Ψ S)

theorem inverse_regular (hg : ContinuousAt g 0) (h₀ : (Ψ 0).det ≠ 0) (i j : Fin r) :
    RegularOverAlgebraics g (fun t => (D.σ t)⁻¹ i j) := by
  have hd : (D.σ 0).det ≠ 0 := by
    rw [← D.moving.self_of_nhds, Matrix.det_mul]
    exact mul_ne_zero D.invertible h₀
  exact RegularOverAlgebraics.matrix_inv D.frameRegular hg hd i j

include D in
/-- Cancellation of the horizontal frame gives a regular marked flag. -/
theorem regular_flag (hg : ContinuousAt g 0) (h₀ : (Ψ 0).det ≠ 0) (i j : Fin r) :
    RegularOverAlgebraics g (fun t => ((Ψ t)⁻¹ * S t) i j) := by
  apply (RegularOverAlgebraics.matrix_mul (A := fun t => (D.σ t)⁻¹)
    (D.inverse_regular hg h₀) D.flagRegular i j).congr
  filter_upwards [inverse_mul_frame_of_horizontal D.analytic D.invertible D.moving D.filtration]
    with t ht
  exact congrArg (fun A : Mat r => A i j) ht.symm

/-- In de Rham coordinates the marking form is the covariant
derivative of the moving frame expressed in its own basis. -/
theorem regular_form (hg : ContinuousAt g 0) (h₀ : (Ψ 0).det ≠ 0)
    (ha : ∀ i j, AnalyticAt ℂ (fun t => Ψ t i j) 0)
    (hd : ∀ k i j, RegularOverAlgebraics g (fun t => derivativeAt D.σ t (Pi.single k 1) i j))
    (ij : Fin r × Fin r) (k : Fin d) :
    RegularOverAlgebraics g (fun t => markingMatrix Ψ t ij k) := by
  let B := fun t => derivativeAt D.σ t (Pi.single k 1) + D.Γ t k * D.σ t
  have hb (i j : Fin r) : RegularOverAlgebraics g (fun t => B t i j) :=
    (hd k i j).add (RegularOverAlgebraics.matrix_mul (A := fun t => D.Γ t k)
      (D.connectionRegular k) D.frameRegular i j)
  apply (RegularOverAlgebraics.matrix_mul (A := fun t => (D.σ t)⁻¹)
    (D.inverse_regular hg h₀) hb ij.1 ij.2).congr
  filter_upwards [markingMatrix_horizontal D.analytic ha D.invertible D.moving D.horizontal]
    with t ht
  exact (ht ij k).symm

theorem relationsPersist (hg : ContinuousAt g 0) (hr : AlgebraicRelationsPersist g)
    (h₀ : (Ψ 0).det ≠ 0) (ha : ∀ i j, AnalyticAt ℂ (fun t => Ψ t i j) 0)
    (hd : ∀ k i j, RegularOverAlgebraics g (fun t => derivativeAt D.σ t (Pi.single k 1) i j)) :
    RelationsPersist (fun t => (Ψ t)⁻¹ * S t) ∧ RelationsPersist (markingMatrix Ψ) :=
  ⟨relationsPersist_of_regular hr (D.regular_flag hg h₀),
    relationsPersist_of_regular hr (D.regular_form hg h₀ ha hd)⟩

/-- On a regular chart there is no separate assumption on the
derivatives of the frame in de Rham coordinates. -/
theorem relationsPersist_of_chart {x : Vec m} {C : Specialization.Chart x d}
    (H : DeRhamComparison C.g Ψ S) (hC : C.Regular) (h₀ : Ψ 0 = 1)
    (ha : ∀ i j, AnalyticAt ℂ (fun t => Ψ t i j) 0) :
    RelationsPersist (fun t => (Ψ t)⁻¹ * S t) ∧ RelationsPersist (markingMatrix Ψ) :=
  H.relationsPersist C.analytic.continuousAt C.relations (by simp [h₀]) ha
    (hC.derivativeAt H.frameRegular)

end DeRhamComparison

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : Vec m} {Z Y : Subvariety X}

/-- The two persistence hypotheses in the ordinary comparison. -/
theorem MarkedGraph.relationsPersist_of_deRham (q : V.MarkedGraph Y)
    {C : Specialization.Chart x q.t} (hc : C.Regular)
    (H : DeRhamComparison C.g q.Ψ (q.S ∘ q.p)) :
    RelationsPersist q.flagFrame ∧ RelationsPersist (markingMatrix q.Ψ) :=
  H.relationsPersist_of_chart hc q.identity q.marking

/-- It suffices to check the horizontal comparison on the relation
locus. The connection need not be given on the ambient chart. -/
theorem FrameChart.ordinaryInput_of_deRham [IrreducibleSpace X]
    (b : V.FrameChart x) (C : Specialization.Chart x d) (hM : M.StableOverAlgebraics)
    (s : b.Source Z) (he : M.arithmeticClosure {b.base 0} = (Y : Set X)) (hc : C.Regular)
    (hp : b.RegularProjection C)
    (H : DeRhamComparison C.g (b.θ ∘ C.g) (b.S ∘ b.π ∘ C.g))
    (hs : ∀ m k K, ∃ B : (V.tensorVariation m k).BoundedPresentation K, B.GenericallyOpenOver Y)
    (hr : (0 : Vec d) ∈ closure {v | (b.restrict C hp he).Representative v}) :
    (b.restrict C hp he).OrdinaryInput Z := by
  let q := b.restrict C hp he
  obtain ⟨hf, hm⟩ := q.relationsPersist_of_deRham hc H
  have hx : b.base 0 ∈ (Z : Set X) := by
    simpa only [s.center, b.π₀] using s.lands.self_of_nhds
  exact q.ordinaryInput_of_identity_fiber hM hx he hf hm (b.source_lift C s)
    (V.sheet_of_arithmeticClosure hM he b.mem hs) hr

end Variation
end ZilberPink.Coordinates
