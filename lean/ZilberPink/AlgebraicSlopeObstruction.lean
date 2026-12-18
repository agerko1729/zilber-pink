import ZilberPink.AlgebraicLine
import ZilberPink.AlgebraicSlope
import ZilberPink.PatchComparison

/-!
# Obstruction to ordinary comparison for a constant variation

For the splitting of slope `√2 + i`, persistence of the rational
relations of the moving flag forces the marking to preserve the
first Hodge line. Some Lie direction of the constant point group
moves that line. This rules out the ordinary input for this
variation itself, independently of the choice of marking germ.
-/

namespace ZilberPink.Coordinates.AlgebraicSlope

open Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
  {Y Z : Subvariety X} (q : (variation M).MarkedGraph Y)

theorem not_lie_le_tangent (hf : RelationsPersist q.flagFrame) :
    ¬ lie (pointGroup 1 a B) ⊆ ((tangentMap q.Ψ).range : Set (Mat 2)) := by
  have hS : ∀ᶠ t in 𝓝 0, q.S t 1 0 = τ * q.S t 0 0 := by
    filter_upwards [q.frame.flags] with t ht
    have hm := column_mem_step a (q.S t) 0
    change (fun i => q.S t i 0) ∈ step (variation M).label (q.S t) 1 at hm
    rw [ht.2] at hm
    exact (step_one _).mp hm
  intro h
  obtain ⟨T, hT, hn⟩ := exists_move
  exact hn (q.tangent_preserves_algebraic_line algebraic hS hf (h hT))

/-- The flags and the Lie bound in the approximation are incompatible
for every pair of subvarieties. -/
theorem not_ordinaryInput [IrreducibleSpace X] : ¬ q.OrdinaryInput Z := by
  intro h
  obtain ⟨t, _, _, _, _, hl⟩ := h.approx
  obtain ⟨i, hi⟩ := hl.exists
  exact not_lie_le_tangent q h.flag hi

/-- Even a sequence of nearby representatives is impossible under
the two relation conditions furnished by a de Rham comparison. -/
theorem not_mem_closure_representative (hf : RelationsPersist q.flagFrame)
    (hm : RelationsPersist (markingMatrix q.Ψ)) :
    (0 : Vec q.t) ∉ closure {v | q.Representative v} := by
  intro hc
  have he := eventually_range_derivativeAt_eq q.marking q.identity hm
  obtain ⟨v, hv, hid, W, _, _, hx, G, hG, hl, hn⟩ := mem_closure_iff_nhds.mp hc _ he
  obtain ⟨hi, hle⟩ := hn.self hx
  apply not_lie_le_tangent q hf
  exact (lieSpace_mono ((variation M).markedGroup_rational hi) hG hle).trans (hl.trans (hv hid).le)

/-- De Rham data themselves exist on every such base plot. Take the
inverse splitting frame as the comparison, so the de Rham frame is
the identity and the connection is zero. -/
noncomputable def patch [IrreducibleSpace X] {x : X} {s : ℕ}
    (L : M.ImmersedPlot (whole X) x s) : (variation M).ArithmeticPatch L where
  i := x
  mem := Set.mem_univ x
  S := fun _ => B
  frame := by
    refine ⟨fun _ _ => analyticAt_const, Eventually.of_forall fun _ => ⟨polarized.basis, fun _ => rfl⟩, ?_⟩
    intro v j
    have hz : (fun i => tangent (fun _ : Vec s => B) v i j) = 0 := by
      ext i
      simp [tangent]
    rw [hz]
    exact zero_in_columnSpace _ _
  c := fun _ => B⁻¹
  analytic := fun _ _ => analyticAt_const
  invertible := (B.isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr polarized.basis)).ne_zero
  deRham := by
    refine ⟨fun _ _ => 0, ?_, ?_, ?_⟩
    · intro i j
      change RegularOverAlgebraics _ (fun _ => (B⁻¹ * B) i j)
      rw [B.nonsing_inv_mul (isUnit_iff_ne_zero.mpr polarized.basis)]
      by_cases h : i = j
      · subst j
        simpa using RegularOverAlgebraics.polynomial (z := M.chart L.j ∘ L.g) 1
      · simpa [h] using RegularOverAlgebraics.polynomial (z := M.chart L.j ∘ L.g) 0
    · intro k i j
      simpa using RegularOverAlgebraics.polynomial (z := M.chart L.j ∘ L.g) 0
    · refine Eventually.of_forall fun t v => ?_
      simp only [smul_zero, Finset.sum_const_zero, zero_mul, neg_zero]
      ext i j
      change fderiv ℂ (fun _ : Vec s => B⁻¹ i j) t v = 0
      simp

/-- At an immersed point of the source, no arithmetic comparison
patch of this variation satisfies the representative condition. -/
theorem not_hasRepresentatives [IrreducibleSpace X] {x : X} {s : ℕ}
    {L : M.ImmersedPlot (whole X) x s} (D : (variation M).ArithmeticPatch L)
    (hM : M.StableOverAlgebraics) (T : M.ImmersedPlot Z x (Order.height Z).toNat) :
    ¬ D.HasRepresentatives hM Z := by
  intro hr
  obtain ⟨w, h, hq, he, _, C, hp, hc, _, hv⟩ := D.exists_chart_with_representatives hM Z T hr
  obtain ⟨H⟩ := D.comparison h hq C hc hp
  let b := (D.frameChart h hq).restrict C hp he
  obtain ⟨hf, hm⟩ := b.relationsPersist_of_deRham hc H
  exact not_mem_closure_representative b hf hm hv

end ZilberPink.Coordinates.AlgebraicSlope
