import ZilberPink.ZLRows
import ZilberPink.ArithmeticFrameChart
import ZilberPink.PrecisionComparison
import ZilberPink.BaseDeRham

/-!
# Restricting a marked affine frame chart to implicit equations

The projection and discrepancy are functions in the ambient
coordinates. Their restrictions give the two maps of a
marked germ. The conditions below are on the affine tangent
space, before a choice of implicit parameters.
-/

namespace ZilberPink.Coordinates.Variation.FrameChart

open Filter Precision Separation
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r m : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : Vec m} (F : V.FrameChart x)
    {s : Finset (Fin m)} {p : PolyField m} {Y : Subvariety X}

def LandsOn (s : Finset (Fin m)) (p : PolyField m) (Y : Subvariety X) : Prop :=
  ∀ᶠ w in 𝓝 x, Locus.values p w - Locus.values p x ∈ Locus.free s → F.base (F.π w) ∈ (Y : Set X)

def onLocus (C : Locus.Chart s p x) (h : F.LandsOn s p Y) : V.MarkedGraph Y where
  s := F.s
  t := Locus.dimension s
  base := F.base
  j := F.j
  chart := F.chart
  analytic := F.analytic
  immersed := F.immersed
  i := F.i
  mem := F.mem
  S := F.S
  frame := F.frame
  p := F.π ∘ C.c
  center := by simp [C.center,F.π₀]
  holomorphic := F.projection.comp_of_eq C.analytic C.center
  lands := by
    have ht : Tendsto C.c (𝓝 0) (𝓝 x) := by simpa only [C.center] using C.analytic.continuousAt.tendsto
    filter_upwards [ht.eventually h,C.equation] with t ht he
    apply ht
    rw [he,add_sub_cancel_left]
    exact (Locus.range_directions s _).mp ⟨t,rfl⟩
  Ψ := F.θ ∘ C.c
  identity := by simp [C.center,F.θ₀]
  marking i j := (F.marking i j).comp_of_eq C.analytic C.center

theorem tangent_onLocus (C : Locus.Chart s p x) (h : F.LandsOn s p Y) (v : Vec (Locus.dimension s)) :
    tangent (F.onLocus C h).Ψ v = derivativeAt F.θ x (fderiv ℂ C.c 0 v) := by
  change derivativeAt (F.θ ∘ C.c) 0 v = _
  rw [derivativeAt_comp (fun i j => C.center.symm ▸ (F.marking i j).differentiableAt)
    C.analytic.differentiableAt,C.center]

/-- Lie directions need only lift modulo the stabilizer. -/
def AffineLifts [IrreducibleSpace X] (s : Finset (Fin m)) (p : PolyField m) (Y : Subvariety X) : Prop :=
  ∃ y ∈ (Y : Set X), ∃ hy : y ∈ V.patch F.i,
    let H := parabolicSpace V.label (V.H F.i (F.base 0))
    V.markedGroup F.i (F.base 0) ⊆ V.markedGroup F.i y ∧
    Filtered.rank H (V.chartLieSpace hy) = V.data.a Y ∧
    ∀ T ∈ V.chartLieSpace hy, ∃ w, (Locus.atPoint p x).mulVec w ∈ Locus.free s ∧
      T - derivativeAt F.θ x w ∈ H

theorem lifts_onLocus [IrreducibleSpace X] (C : Locus.Chart s p x) (h : F.LandsOn s p Y)
    (hL : F.AffineLifts s p Y) :
    (F.onLocus C h).Lifts := by
  obtain ⟨y,hy,hi,hG,hr,hl⟩ := hL
  refine ⟨y,hy,hi,hG,hr,fun T hT => ?_⟩
  obtain ⟨w,hw,he⟩ := hl T hT
  obtain ⟨v,rfl⟩ := (C.tangent w).mpr hw
  exact ⟨v,(F.tangent_onLocus C h v).symm ▸ he⟩

/-- The selected projection factors through the base on
horizontal tangent vectors. The form cuts out directions
preserving the marking to first order modulo the stabilizer. -/
def AffineRows {b k : ℕ} (s : Finset (Fin m)) (p : PolyField m)
    (A : Matrix (Fin b) (Fin m) ℂ) (P : Matrix (Fin k) (Fin m) ℂ) : Prop :=
  ∃ π : Vec F.s →ₗ[ℂ] Vec k, ∀ w, (Locus.atPoint p x).mulVec w ∈ Locus.free s →
    A.mulVec w = 0 → π (fderiv ℂ F.π x w) = P.mulVec w ∧
      derivativeAt F.θ x w ∈ parabolicSpace V.label (V.H F.i (F.base 0))

theorem kernel_onLocus {L : Ultrafilter ℕ} {u : ℕ → ℕ} {z : ℕ → Vec m}
    (N : Locus.MaximalSystem L u z) {a b k : ℕ} (F : V.FrameChart (z a))
    (C : Locus.Chart N.s (N.p a) (z a)) (h : F.LandsOn N.s (N.p a) Y)
    {A : ℕ → Matrix (Fin b) (Fin m) (JetRing m)} {P : Matrix (Fin k) (Fin m) ℂ}
    (hR : F.AffineRows N.s (N.p a) (systemAt A z a) P) :
    (F.onLocus C h).KernelLifts (systemAt (N.rows A) z a) P := by
  obtain ⟨π,hπ⟩ := hR
  refine ⟨π,fun w hw => ?_⟩
  obtain ⟨ht,hh⟩ := N.kernel_rows hw
  obtain ⟨hP,hM⟩ := hπ w ht hh
  obtain ⟨v,hv⟩ := (C.tangent w).mpr ht
  refine ⟨v,?_,?_⟩
  · change π (fderiv ℂ (F.π ∘ C.c) 0 v) = _
    rw [fderiv_comp _ (C.center.symm ▸ F.projection.differentiableAt) C.analytic.differentiableAt,
      ContinuousLinearMap.comp_apply,C.center,hv]
    exact hP
  rw [F.tangent_onLocus C h v,hv]
  exact hM

end
end ZilberPink.Coordinates.Variation.FrameChart
