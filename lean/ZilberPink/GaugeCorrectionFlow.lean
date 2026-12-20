import ZilberPink.GaugeCorrectionPaths
import ZilberPink.LineJetConjugate

/-!
# The conjugate bracket stays horizontal

The transfer by Taylor series is made at an algebraic
ordinary parameter. Analytic continuation on a disk
then works at arbitrary ordinary parameters.
-/

namespace ZilberPink.Fuchsian.FilteredLine

open Matrix Coordinates Filter Metric DiskFlow LineJet
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {A : Data r} {x : ℂ} {W : ℂ → Mat r}

def FlatData (P : Finset ℂ) (A : Data r) : Prop :=
  ∀ x ∉ P, ∀ W : ℂ → Mat r, (∀ᶠ t in 𝓝 x, Fundamental (A none) W t) →
    ∀ᶠ t in 𝓝 x, BracketMap (W t) (pullOp (bracket A x) (W x)) (bracket A t)

private theorem flat_near (F : Flow A x) (hF : F.Flat) (hW : ∀ᶠ t in 𝓝 x, Fundamental (A none) W t) :
    ∀ᶠ t in 𝓝 x, BracketMap (W t) (pullOp (bracket A x) (W x)) (bracket A t) := by
  have hd := hW.self_of_nhds.1
  filter_upwards [F.normalized hW,hF] with t ht he
  have hh := he.mul (bracketMap_pullOp _ hd)
  rwa [ht,mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),mul_one] at hh

theorem flatData_of_algebraic (ha : RationalInParameter P A)
    (h : ∀ t ∉ P, IsAlgebraic ℚ t → ∃ F : Flow A t, F.Flat) : FlatData P A := by
  intro x hx W hw
  obtain ⟨R,hR,hk⟩ := Metric.mem_nhds_iff.mp
    (hw.and (P.finite_toSet.isClosed.isOpen_compl.eventually_mem hx))
  let S := ball x R
  have hx' : x ∈ S := mem_ball_self hR
  have hh : ∀ᶠ t in 𝓝 (fun _ : Fin 1 => x), t 0 ∈ S :=
    (continuous_apply _).continuousAt.eventually (isOpen_ball.eventually_mem hx')
  obtain ⟨t,ht,ht',_⟩ := mem_closure_iff_nhds.mp (Specialization.algebraic_dense (fun _ : Fin 1 => x)) _ hh
  let z := t 0
  have hz : z ∈ S := ht
  obtain ⟨F,hF⟩ := h z (hk hz).2 (ht' 0)
  let b := pullOp (bracket A z) (W z)
  have he : ∀ᶠ w in 𝓝 z, BracketMap (W w) b (bracket A w) :=
    flat_near F hF ((isOpen_ball.eventually_mem hz).mono fun _ hu => (hk hu).1)
  have hA : AnalyticOnNhd ℂ W S :=
    (show DifferentiableOn ℂ W S from fun _ hu => (hk hu).1.2.differentiableAt.differentiableWithinAt).analyticOnNhd isOpen_ball
  have hd (w) (hu : w ∈ S) : BracketMap (W w) b (bracket A w) := by
    intro u v
    have hl : AnalyticOnNhd ℂ (fun s => (W s).mulVec (b u v)) S :=
      fun s hs => analytic_action (hA s hs) analyticAt_const
    have hr : AnalyticOnNhd ℂ (fun s => bracket A s ((W s).mulVec u) ((W s).mulVec v)) S :=
      fun s hs => analytic_bracket (fun i => ha.analytic i (hk hs).2)
        (analytic_action (hA s hs) analyticAt_const) (analytic_action (hA s hs) analyticAt_const)
    exact hl.eqOn_of_preconnected_of_eventuallyEq hr (convex_ball _ _).isPreconnected hz
      (he.mono fun _ hh => hh u v) hu
  rw [← (hd x hx').eq_pullOp hw.self_of_nhds.1]
  exact (isOpen_ball.eventually_mem hx').mono hd

open AffineLine

variable {V : Variation (model P) r} {z : Space P} {D : V.MonodromySplit (smooth P) z}
    {a : Fin D.s → ℤ} {U : Data D.s}

theorem Presents.flat_conjugate (h : Presents D a U) (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (σ : ArithmeticAut) :
    FlatData P (act U σ) := by
  have ha : RationalInParameter P (act U σ) := fun i => (h.1 i).conjugated hp σ
  refine flatData_of_algebraic ha fun t ht hq => ?_
  obtain ⟨F⟩ := exists_flow h.1 ht
  obtain ⟨G⟩ := exists_flow ha ht
  exact ⟨G,(F.flat_of_presents h ht).acted σ G h.1 hp ht hq⟩

end
end ZilberPink.Fuchsian.FilteredLine
