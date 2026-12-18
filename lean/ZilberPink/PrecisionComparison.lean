import ZilberPink.ListVanishing
import ZilberPink.OrdinaryComparison

/-!
# Comparison from low equations and a representative with gap (§8.2)

The equations must imply a detector condition and an orbit
rank bound for the moving flags. They need not define the
orbit closure. We require the representative, the low test
properties, the affine system and its geometric interpretation.
No comparison theorem supplying these data is proved.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Precision Tensor
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
  {M : ProjectiveModel X n} {V : Variation M r} {Y : Subvariety X}

namespace MarkedGraph

variable (q : V.MarkedGraph Y) {I : Type}

/-- The equations suffice to test a rational group's detecting
line and its rank. The group and detector are fixed on the germ. -/
def DetectsFlag (Z : Subvariety X) (c : Vec q.t → I → ℂ)
    (E : Finset (MvPolynomial I ℂ)) : Prop :=
  ∃ (G : Set (Mat r)) (hG : RationalGroup G) (D : LineDetector G),
    ∀ᶠ v in 𝓝 0, (∀ e ∈ E, MvPolynomial.eval (c v) e = 0) →
      (∀ s, Tensor.weight V.weight V.label s < 0 → (rho D.m D.k (q.flagFrame v)⁻¹).mulVec D.v s = 0) ∧
      Filtered.rank (parabolicSpace V.label (q.flagFrame v)) (lieSpace hG) ≤ V.data.a Z

theorem flagBound_of_equations {Z : Subvariety X} {c : Vec q.t → I → ℂ}
    {E : Finset (MvPolynomial I ℂ)} (hd : q.DetectsFlag Z c E)
    (he : ∀ᶠ t in 𝓝 0, ∀ e ∈ E, MvPolynomial.eval (c t) e = 0) : q.FlagBound Z := by
  obtain ⟨G, hG, D, h⟩ := hd
  have hv := (h.and he).mono (fun _ h => h.1 h.2)
  have hH := V.polarized q.i (q.base 0) q.mem
  have h₀ : q.flagFrame 0 = q.S 0 := by simp [flagFrame, q.identity, q.center]
  have ha : ∀ i j, AnalyticAt ℂ (fun t => q.flagFrame t i j) 0 :=
    analytic_mul_frame (analytic_inverse_frame q.marking (by simp [q.identity]))
      (fun i j => (q.frame.analytic i j).comp_of_eq q.holomorphic q.center)
  have hi : (q.flagFrame 0).det ≠ 0 := by rw [h₀]; exact q.frame.flags.self_of_nhds.1
  have hs : ∀ a, step V.label (q.flagFrame 0) a = step V.label (V.H q.i (q.base 0)) a := by
    rw [h₀]
    exact q.frame.flags.self_of_nhds.2
  have hp := (weight_zero_iff_filtered hH D.integral.real hi hs).mpr hv.self_of_nhds.1
  refine (D.rank_frameDerivative_le hG hH.basis ha hi hs hp (hv.mono fun _ h => h.1)).trans ?_
  rw [← parabolicSpace_eq_of_step_eq hs]
  exact hv.self_of_nhds.2

end MarkedGraph

/-- An affine system for a sequence of germs. The number of
source directions is eventually constant. The charts themselves
may have different dimensions. -/
structure PrecisionInput (V : Variation M r) (L : Ultrafilter ℕ) (u : ℕ → ℕ) (g : ℝ)
    (Z Y : ℕ → Subvariety X) where
  k : ℕ
  dim : ∀ᶠ a in (L : Filter ℕ), (Order.height (Z a)).toNat = k
  m : ℕ
  b : ℕ
  s : ℕ
  x : ℕ → Fin m → ℂ
  z : ℕ → Fin m → ℂ
  v : ℕ → Matrix (Fin m) (Fin k) ℂ
  sample : Samples L u g x v
  close : ∀ i, Negligible L u g (fun a => x a i - z a i)
  gap : Gap L u g z
  q : ∀ a, V.MarkedGraph (Y a)
  chart : ∀ a, Vec (q a).t → Fin m → ℂ
  center : ∀ᶠ a in (L : Filter ℕ), chart a 0 = z a ∧ AnalyticAt ℂ (chart a) 0 ∧
    Function.Injective (fderiv ℂ (chart a) 0)
  exactLocus : ∀ f, LowHeight L u f → (∀ᶠ a in (L : Filter ℕ), MvPolynomial.eval (z a) (f a) = 0) →
    ∀ᶠ a in (L : Filter ℕ), ∀ᶠ t in 𝓝 0, MvPolynomial.eval (chart a t) (f a) = 0
  E : ℕ → Finset (MvPolynomial (Fin m) ℂ)
  low : LowHeightList L u E
  vanishes : ∀ᶠ a in (L : Filter ℕ), ∀ e ∈ E a, MvPolynomial.eval (x a) e = 0
  detects : ∀ᶠ a in (L : Filter ℕ), (q a).DetectsFlag (Z a) (chart a) (E a)
  lifts : ∀ᶠ a in (L : Filter ℕ), (q a).Lifts
  F : ℕ → Matrix (Fin b) (Fin m) (MvPolynomial (Fin m) ℂ)
  matrix : LowMatrix L u F
  rows : SampleRows L u F x z v
  P : ℕ → Matrix (Fin s) (Fin m) ℂ
  Q : ℕ → Matrix (Fin k) (Fin s) ℂ
  projection : ∀ i j, Moderate L u g (fun a => P a i j)
  inverse : ∀ i j, Moderate L u g (fun a => Q a i j)
  left : ∀ᶠ a in (L : Filter ℕ), Q a * (P a * v a) = 1
  kernel : ∀ᶠ a in (L : Filter ℕ), (q a).KernelLifts (systemAt F z a) (P a)

theorem PrecisionInput.comparison {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ}
    {Z Y : ℕ → Subvariety X} (e : V.PrecisionInput L u g Z Y)
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) :
    ∀ᶠ a in (L : Filter ℕ), Nonempty (V.ComparisonGerm (Z a) (Y a)) := by
  have hv := e.low.eventually_vanish_germ hu e.sample.point e.close e.gap e.vanishes e.exactLocus
  apply MarkedGraph.eventually_comparison e.sample hu e.close e.gap e.matrix e.rows
    e.projection e.inverse e.left Z Y
  filter_upwards [e.dim, hv, e.detects, e.lifts, e.kernel] with a hd he ht hl hk
  exact ⟨hd, e.q a, hl, (e.q a).flagBound_of_equations ht he, hk⟩

end ZilberPink.Coordinates.Variation
