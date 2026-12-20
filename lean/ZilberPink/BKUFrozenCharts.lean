import ZilberPink.BKUJetConverse
import ZilberPink.UpperChartsBlock
import ZilberPink.ZFFreeze

/-!
# Arithmetic charts after adjoining a constant Hodge fiber

The constant comparison matrix is the inverse of the splitting
frame. Its de Rham flag frame is the identity and its connection
is zero, even when the splitting frame has transcendental entries.
-/

namespace ZilberPink.Coordinates.Variation

open Filter
open scoped Topology
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [IrreducibleSpace X] [TopologicalSpace Y]
    {n m r s d : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel Y m}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d}

namespace ArithmeticPatch

/-- On any immersed chart choose the marking of the constant
pullback to coincide with a prescribed source marking. -/
def constantFiber (W : Variation N s) (u : Y) (i : X) (L : M.ImmersedPlot (whole X) x d) :
    (W.pullback (M.regular_const N u)).ArithmeticPatch L :=
  let B := W.H u u
  let hB : B.det ≠ 0 := (W.polarized u u (W.covers u)).basis
  { i := i
    mem := W.covers u
    S := fun _ => B
    frame := by
      refine ⟨fun _ _ => analyticAt_const, Eventually.of_forall fun _ => ⟨hB, fun _ => rfl⟩, ?_⟩
      intro v j
      have hz : (fun k => tangent (fun _ : Vec d => B) v k j) = 0 := by
        ext k
        simp [tangent]
      rw [hz]
      exact zero_in_columnSpace _ _
    c := fun _ => B⁻¹
    analytic := fun _ _ => analyticAt_const
    invertible := (B.isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr hB)).ne_zero
    deRham := by
      refine ⟨fun _ _ => 0, ?_, ?_, ?_⟩
      · intro j k
        change RegularOverAlgebraics _ (fun _ => (B⁻¹ * B) j k)
        rw [B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hB)]
        by_cases h : j = k
        · subst k
          simpa using RegularOverAlgebraics.polynomial (z := M.chart L.j ∘ L.g) 1
        · simpa [h] using RegularOverAlgebraics.polynomial (z := M.chart L.j ∘ L.g) 0
      · intro l j k
        simpa using RegularOverAlgebraics.polynomial (z := M.chart L.j ∘ L.g) 0
      · refine Eventually.of_forall fun t v => ?_
        simp only [smul_zero, Finset.sum_const_zero, zero_mul, neg_zero]
        ext j k
        change fderiv ℂ (fun _ : Vec d => B⁻¹ j k) t v = 0
        simp }

/-- Adjoin the fiber of any variation of the same weight on the left. -/
def adjoinFiber (D : V.ArithmeticPatch L) (W : Variation N s) (u : Y) (hw : W.weight = V.weight) :
    ((W.pullback (M.regular_const N u)).directSum V hw).ArithmeticPatch L :=
  (constantFiber W u D.i L).directSum D hw rfl

def frozenPair (D : V.ArithmeticPatch L) (u : X) : (V.frozenPair u).ArithmeticPatch L :=
  D.adjoinFiber V u rfl

@[simp] theorem frozenPair_i (D : V.ArithmeticPatch L) (u : X) : (D.frozenPair u).i = D.i := rfl

end ArithmeticPatch

theorem HasArithmeticCharts.adjoinFiber {A : Set X} (h : V.HasArithmeticCharts A)
    (W : Variation N s) (u : Y) (hw : W.weight = V.weight) :
    ((W.pullback (M.regular_const N u)).directSum V hw).HasArithmeticCharts A := by
  intro x hx
  obtain ⟨d,L,⟨D⟩⟩ := h x hx
  exact ⟨d,L,⟨D.adjoinFiber W u hw⟩⟩

theorem HasArithmeticCharts.frozenPair {A : Set X} (h : V.HasArithmeticCharts A) (u : X) :
    (V.frozenPair u).HasArithmeticCharts A :=
  h.adjoinFiber V u rfl

end
end ZilberPink.Coordinates.Variation
