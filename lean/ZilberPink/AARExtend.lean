import ZilberPink.AARDisplaced
import ZilberPink.AARRational
import ZilberPink.AARRows

/-!
# The extended affine germ

Exact projection of tangent spaces transfers both linear
tests to the extended representative. Displacement remains
negligible because the added coordinates are analytic.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r

variable {D} {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {Z : ℕ → Subvariety X}
    {A : Matrix (Fin (r*r)) (Fin (n+r*r)) (JetRing (n+r*r))}

namespace ShiftedData

variable (e : D.ShiftedData I u g y Z A)

def coords := D.extendFrame ∘ e.z

def chart (a : ℕ) : V.FrameChart (e.coords a) :=
  (e.F a).extendBy (Fin.castAddEmb (r*r)) (D.base_extendFrame (e.z a))

theorem coords_proj (a : ℕ) : e.coords a ∘ Fin.castAddEmb (r*r) = e.z a := D.base_extendFrame _

theorem coords_limit : Tendsto e.coords (I : Filter ℕ) (𝓝 (D.flagGraph x)) :=
  D.extendFrame_analytic.continuousAt.tendsto.comp e.limit

theorem coords_close (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x))) (i : Fin (ν+r*r)) :
    Negligible I u g (fun a => D.flagGraph (y a) i - e.coords a i) :=
  negligible_analytic_coords hu (D.germAnalytic_graph.continuousAt.tendsto.comp hy) e.close D.extendFrame_analytic i

theorem represents : ∀ᶠ a in (I : Filter ℕ), RepresentsBase (L := L) (e.z a) := by
  filter_upwards [e.origin,e.recovers] with a ho hr
  have he := (ho (e.z a)).1
  rw [(e.F a).π₀] at he
  unfold RepresentsBase
  rw [← he]
  exact hr.2.1

theorem chart_recovers : ∀ᶠ a in (I : Filter ℕ), (e.chart a).RecoversBase (flagIndices n r) L.j :=
  e.recovers.mono fun a ha => (e.F a).extendBy_recovers _ (e.coords_proj a) ha

variable (G : Locus.MaximalSystem I u e.coords)

theorem chart_lifts (hu : Tendsto u (I : Filter ℕ) atTop) :
    ∀ᶠ a in (I : Filter ℕ), (e.chart a).AffineLifts G.s (G.p a) (e.B.Y a) := by
  filter_upwards [G.tangent_rows (Fin.castAddEmb (r*r)) e.N e.coords_proj hu,e.lifts] with a he hl
  exact (e.F a).extendBy_lifts _ (e.coords_proj a) he hl

theorem chart_rows (hu : Tendsto u (I : Filter ℕ) atTop) :
    ∀ᶠ a in (I : Filter ℕ), (e.chart a).AffineRows G.s (G.p a)
      (systemAt (fun _ => flagRows A) e.coords a) (flagProjection n r) := by
  filter_upwards [G.tangent_rows (Fin.castAddEmb (r*r)) e.N e.coords_proj hu,e.rows] with a he hr
  change (e.chart a).AffineRows _ _ ((flagRows A).map (eval (e.coords a))) _
  rw [eval_flagRows,show FrameTuple.base ν r (e.coords a) = e.z a from e.coords_proj a]
  exact (e.F a).extendBy_rows _ (e.coords_proj a) he (FrameTuple.baseMatrix ν r)
    (FrameTuple.mulVec_baseMatrix ν r) hr

end ShiftedData

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
