import ZilberPink.PeriodBounds.Counting
import ZilberPink.PointBounds.Height

/-!
# Full point Lie projectors on a compact subset of one marking

The integral transition carries a least clearing integer into this
marking. The diagonal Weil forms there are locally bounded, so each
cleared entry is at most a constant times the least denominator.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Filter Matrix Set EndHodge GradingProjector RationalAdvance
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) {i y : B.X} {K : Set B.M.Points}

private theorem chart_clears (hy : y ∈ V.patch i)
    (P : Projector (form (V.Q i)) (subspace (V.chartLieSpace hy))) :
    ∃ d : ℤ, d ≠ 0 ∧ d.natAbs = lieDenominator V (point y) ∧
      FixedSpan.Integral ((d : ℂ) • P.val) := by
  obtain ⟨x, hx, _, S, d, hd, hS, he⟩ := lieDenominator_spec V (point y)
  have : x = y := mem_singleton_iff.mp hx
  subst x
  let e := V.transition hy (V.covers y)
  have hg : e.act '' V.markedGroup y y = V.markedGroup i y :=
    e.pointGroup_eq (V.compatibility _ _ _ hy (V.covers y))
  have hl : e.act '' (V.pointLieSpace y : Set (Mat r)) = (V.chartLieSpace hy : Set (Mat r)) := by
    have hb : MapsTo e.reverse.act (V.markedGroup i y) (V.markedGroup y y) := by
      rw [← hg]
      rintro _ ⟨T, hT, rfl⟩
      rwa [e.reverse_act]
    refine subset_antisymm (image_subset_iff.mpr (e.maps_lie (image_subset_iff.mp hg.le))) ?_
    exact fun T hT => ⟨_, e.reverse.maps_lie hb hT, e.act_reverse T⟩
  have hB := V.polarized i y hy
  obtain ⟨S', _, hs⟩ := S.exists_marked (V.transition_integral hy (V.covers y))
    (V.polarized y y (V.covers y)).nondegenerate hB.nondegenerate (V.isometry _ _ _ hy (V.covers y)) hl
  rw [P.unique S' (EndHodge.polarized hB)]
  exact ⟨d, hd, he, hs d hS⟩

private theorem compact_weil (hK : IsCompact K) (hi : ∀ x ∈ K, B.M.value x ∈ V.patch i) :
    ∃ U : ℕ, 1 ≤ U ∧ ∀ y, B.M.point y ∈ K →
      ∀ j, (weilForm V.weight V.label (V.Q i) (V.H i y) j j).re ≤ U := by
  let D := fun x : B.M.Points => fun j =>
    (weilForm V.weight V.label (V.Q i) (V.H i (B.M.value x)) j j).re
  have h (x : K) : ∃ n : ℕ, ∀ᶠ z in 𝓝 x.val, ∀ j, D z j ≤ n := by
    obtain ⟨u, _, hu⟩ := V.near_weil_bound B.smooth (hi x x.property)
    obtain ⟨n, hn⟩ := exists_nat_ge u
    refine ⟨n, ?_⟩
    rw [← B.M.point_value x.val, B.M.eventually_point_iff]
    exact hu.mono fun _ hz j => (hz j).trans hn
  choose N hN using h
  obtain ⟨F, hF⟩ := hK.elim_nhds_subcover' (fun x hx => {z | ∀ j, D z j ≤ N ⟨x, hx⟩})
    (fun x hx => hN ⟨x, hx⟩)
  refine ⟨F.sup N + 1, by omega, fun y hy j => ?_⟩
  obtain ⟨x, hx, hz⟩ := mem_iUnion₂.mp (hF hy)
  exact (hz j).trans (Nat.cast_le.mpr ((Finset.le_sup (f := N) hx).trans (Nat.le_succ _)))

/-- The elementwise norm is uniformly bounded. The rational height
uses one common denominator for all entries of the full projector. -/
theorem compact_height (hK : IsCompact K) (hi : ∀ x ∈ K, B.M.value x ∈ V.patch i) :
    ∃ C : ℝ, 0 < C ∧ ∀ y, B.M.point y ∈ K → ∀ (hy : y ∈ V.patch i)
      (P : Projector (form (V.Q i)) (subspace (V.chartLieSpace hy))),
      ‖P.val‖ ≤ C ∧ BoundedRatios (pack P.val) (C * lieDenominator V (point y)) := by
  obtain ⟨U, hU, hu⟩ := compact_weil V.endomorphisms.endomorphisms hK hi
  obtain ⟨c, _, hc⟩ := Tensor.polynomial_pair_bound 1 1 0 (label (label V.label)) (form (form (V.Q i)))
  let C : ℝ := (c * r * U : ℕ) + 1
  have hC : 1 ≤ C := le_add_of_nonneg_left (Nat.cast_nonneg _)
  refine ⟨C, zero_lt_one.trans_le hC, fun y hyK hy P => ?_⟩
  obtain ⟨d, hd, he, hd'⟩ := chart_clears V hy P
  have hn : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  have hB := V.polarized i y hy
  let G := V.markedGroup_rational hy
  have hm := (balanced_vector (EndHodge.polarized hB) hn P.val).mpr
    (P.commute hB (GradingLie.rational_lie G) (GradingLie.closed_lie G) (grade_mem_lie _ _ _ hB.basis))
  have hh := hc _ U (EndHodge.polarized (EndHodge.polarized hB)) hU (hu y hyK)
    _ (integral_vector hd') hm (d.natAbs * r) (projector_norm hB P d)
  have ha : ‖(d : ℂ)‖ = (d.natAbs : ℝ) := by
    rw [Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs]
  rw [show c * U ^ (1 * 1) * (d.natAbs * r) = c * r * U * d.natAbs by ring, Nat.cast_mul, ← ha] at hh
  have hb (j k) : ‖((d : ℂ) • P.val) j k‖ ≤ C * ‖(d : ℂ)‖ := by
    have ht := (norm_le_pi_norm (vector (d : ℂ) P.val) (Tensor.singleIndex (Segre.index j k))).trans hh
    simp only [vector, Tensor.singleWord_index, pack_index] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))
  rw [← he, ← ha]
  refine ⟨?_, d, hd, le_mul_of_one_le_left (norm_nonneg _) hC, fun j => ?_⟩
  · apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hC)).mpr
    intro j
    apply (pi_norm_le_iff_of_nonneg (zero_le_one.trans hC)).mpr
    intro k
    apply (mul_le_mul_iff_left₀ (norm_pos_iff.mpr hn)).mp
    rw [mul_comm ‖P.val j k‖, ← norm_mul]
    exact hb j k
  obtain ⟨a, ha'⟩ := hd' (finProdFinEquiv.symm j).1 (finProdFinEquiv.symm j).2
  exact ⟨a, ha'.symm, ha' ▸ hb _ _⟩

end
end ZilberPink.Coordinates.HorizontalDimension

/-!
## Counting optimal points represented by a surface of projectors

The constants may depend on the family and the compact sets. A point
may have many witnesses. The bound counts it only once.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Filter EndHodge
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B C : ModelObj} {r : ℕ} {V : Variation B.M r} {Y : Subvariety B.X}
  {T : Subvariety C.X} {i : B.X} {A : C.X → Mat (r*r)}
  {K : Set B.M.Points} {L : Set (Mat (r*r))}

/-- The matrix part of each pair has bounded rational coordinates. -/
theorem compact_surface_samples (hK : IsCompact K) (hi : ∀ y ∈ K, B.M.value y ∈ V.patch i)
    (hL : IsCompact L) {S : Set (B.M.Points × Mat (r*r))} (hS : S ⊆ K ×ˢ L)
    (ho : ∀ z ∈ S, point (pairValue z) ∈ optima V.data.e (inside (Y : Set B.X)) ∧
      Represents V i {z.2} (pairValue z))
    (hT : sdim T ≤ 2) (hA : RegularMatrix C A) (hD : ∀ z ∈ S, z.2 ∈ A '' (T : Set C.X))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ H : ℝ, 1 ≤ H →
      let U := {x | ∃ z ∈ S, pairValue z = x ∧ BoundedRatios (pairEntries z) H}
      U.Finite ∧ (U.ncard : ℝ) ≤ c * H^ε := by
  apply ImageBound.subpower _ ε hε
  intro k
  apply ImageBound.of_ultrafilters (hK.prod hL) hS
  rintro G hG ⟨x,P⟩ hx hc
  have hu : ∀ᶠ z in (G : Filter (B.M.Points × Mat (r*r))), z ∈ S := hG
  have hopt := hu.mono ho
  have hd := DimAtMost.regular_family (d := 2) hT hA (hu.mono hD)
  have hconv : (G : Filter _) ≤ 𝓝 (B.M.point (B.M.value x), P) := hc
  exact AlongArc.bound k (along_arc_marked (hi x hx.1) hconv hopt hd)
    (fun h => finite_marked (hi x hx.1) hconv hopt h)

end
end ZilberPink.Coordinates.HorizontalDimension

namespace ZilberPink.Coordinates.HorizontalDimension

open Set EndHodge GradingProjector RationalAdvance
open scoped Matrix.Norms.Elementwise
noncomputable section

variable {B C : ModelObj} {r : ℕ} {V : Variation B.M r} {Y : Subvariety B.X}
  {T : Subvariety C.X} {i : B.X} {A : C.X → Mat (r*r)} {K : Set B.M.Points}

/-- On a compact subset of one marking, count source-optimal points by their
least Lie denominator when the full point Lie projectors belong to a fixed
algebraic family of dimension at most two. The family need not be compact. -/
theorem compact_surface_projectors (hK : IsCompact K) (hi : ∀ x ∈ K, B.M.value x ∈ V.patch i)
    (hT : sdim T ≤ 2) (hA : RegularMatrix C A) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ H : ℝ, 1 ≤ H →
      let U := {y | B.M.point y ∈ K ∧ point y ∈ optima V.data.e (inside (Y : Set B.X)) ∧
        (lieDenominator V (point y) : ℝ) ≤ H ∧
        ∃ (hy : y ∈ V.patch i) (P : Projector (form (V.Q i)) (subspace (V.chartLieSpace hy))),
          P.val ∈ A '' (T : Set C.X)}
      U.Finite ∧ (U.ncard : ℝ) ≤ c * H^ε := by
  obtain ⟨R, hR, hb⟩ := compact_height V hK hi
  let L := Metric.closedBall (0 : Mat (r*r)) R
  let S : Set (B.M.Points × Mat (r*r)) := {z | z ∈ K ×ˢ L ∧
    point (pairValue z) ∈ optima V.data.e (inside (Y : Set B.X)) ∧
    Represents V i {z.2} (pairValue z) ∧ z.2 ∈ A '' (T : Set C.X)}
  obtain ⟨c, hc, h⟩ := compact_surface_samples (S := S) (Y := Y) hK hi (isCompact_closedBall _ _)
    (fun _ hz => hz.1) (fun _ hz => ⟨hz.2.1, hz.2.2.1⟩) hT hA (fun _ hz => hz.2.2.2) ε hε
  let D := max 1 R
  have hD : 1 ≤ D := le_max_left _ _
  refine ⟨c * D^ε, by positivity, ?_⟩
  intro H hH U
  obtain ⟨hf, hn⟩ := h (D * H) (one_le_mul_of_one_le_of_one_le hD hH)
  have hu : U ⊆ {y | ∃ z ∈ S, pairValue z = y ∧ BoundedRatios (pairEntries z) (D * H)} := by
    rintro y ⟨hyK, ho, hd, hy, P, hp⟩
    obtain ⟨hr, hw⟩ := hb y hyK hy P
    refine ⟨(B.M.point y, P.val), ⟨⟨hyK, mem_closedBall_zero_iff.mpr hr⟩, ho,
      Represents.of_projector P (mem_singleton _), hp⟩, rfl, hw.mono ?_⟩
    exact mul_le_mul (le_max_right _ _) hd (Nat.cast_nonneg _) (zero_le_one.trans hD)
  rw [Real.mul_rpow (zero_le_one.trans hD) (zero_le_one.trans hH), ← mul_assoc c] at hn
  exact ⟨hf.subset hu, (Nat.cast_le.mpr (ncard_le_ncard hu hf)).trans hn⟩

end
end ZilberPink.Coordinates.HorizontalDimension
