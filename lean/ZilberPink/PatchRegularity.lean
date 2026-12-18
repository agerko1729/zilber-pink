import ZilberPink.ArithmeticPatch
import ZilberPink.SmoothImmersion

/-!
# De Rham regularity on the arithmetic frame locus

A specialization of the joint tuple specializes its base coordinates.
Near the center this base tuple already lies in the base model. Thus
the analytic inverse chart recovers the base projection exactly, even
though the inverse need not be regular over the algebraic numbers.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r s d : ℕ} {M : ProjectiveModel X n} {V : Variation M r} {x : X}
    {L : M.ImmersedPlot (whole X) x s} (D : V.ArithmeticPatch L) {w : Vec n}
    (h : D.Shift (L.q w)) (hq : AnalyticAt ℂ L.q w)
    (C : Specialization.Chart (D.lift w) d)

theorem regularProjection
    (he : ∀ᶠ y in 𝓝 w, Specialization.Specializes w y → M.chart L.j (L.g (L.q y)) = y) :
    (D.frameChart h hq).RegularProjection C := by
  have ht : Tendsto (FrameTuple.base n r ∘ C.g) (𝓝 0) (𝓝 w) := by
    have ha := (FrameTuple.analytic_base n r (D.lift w)).comp_of_eq C.analytic C.center
    simpa only [Function.comp_apply, C.center, lift, FrameTuple.base_pack] using ha.continuousAt.tendsto
  intro i
  apply (FrameTuple.regular_base n r C.g i).congr
  filter_upwards [C.lands, ht.eventually he] with t hs he'
  have hsp := FrameTuple.specializes_base (n := n) (r := r) hs
  have hww : FrameTuple.base n r (D.lift w) = w := FrameTuple.base_pack _ _
  rw [hww] at hsp
  have hv := he' hsp
  change FrameTuple.base n r (C.g t) i =
    M.chart L.j (L.g (L.q w + (L.q (FrameTuple.base n r (C.g t)) - L.q w))) i
  rw [add_sub_cancel]
  exact congrFun hv.symm i

/-- The coefficients of the connection on the arithmetic
chart are obtained by the chain rule in the base coordinates. -/
theorem comparison (hc : C.Regular) (hp : (D.frameChart h hq).RegularProjection C) :
    let b := D.frameChart h hq
    Nonempty (DeRhamComparison C.g (b.θ ∘ C.g) (b.S ∘ b.π ∘ C.g)) := by
  let b := D.frameChart h hq
  let p := b.π ∘ C.g
  have hpa : AnalyticAt ℂ p 0 := b.projection.comp_of_eq C.analytic C.center
  have hp₀ : p 0 = 0 := by simp [p, C.center, b.π₀]
  have hn : (D.c (L.q w + 0)).det ≠ 0 := by simpa only [add_zero] using h.invertible
  obtain ⟨E⟩ := h.deRham
  exact E.pullback hc hpa hp₀ h.base h.analytic hn hp (FrameTuple.regular_matrix n r C.g)

end ZilberPink.Coordinates.Variation.ArithmeticPatch
