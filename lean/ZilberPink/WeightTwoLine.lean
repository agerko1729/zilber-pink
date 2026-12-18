import ZilberPink.AffineLine
import ZilberPink.Constant
import ZilberPink.PatchComparison
import ZilberPink.RepresentativeObstruction

/-!
# The constant line of type (1,1) and the representative condition

Use the identity as comparison matrix and as filtration frame,
with zero connection. These choices satisfy the analytic and
arithmetic patch conditions. The arithmetic relations fix the
comparison matrix, so the marking cannot lift the weight direction.
No comparison theorem for path-geometric triples is asserted for
this choice of matrix.
-/

namespace ZilberPink.Coordinates.WeightTwoLine

open Filter
open scoped Topology

noncomputable section

private theorem piece_cases {v : Vec 1} {p : ℤ} (hv : v ∈ piece (fun _ => 1) 1 p) :
    p = 1 ∨ v = 0 := by
  by_cases h : p = 1
  · exact Or.inl h
  obtain ⟨u, hu, he⟩ := hv
  have hz : u = 0 := funext fun i => hu i (Ne.symm h)
  exact Or.inr (by rw [← he, hz, Matrix.mulVec_zero])

/-- The one-dimensional rational pairing and frame are identities. -/
theorem polarized : Polarized 2 (fun _ : Fin 1 => 1) 1 1 := by
  refine ⟨by simp, by simp, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [Subsingleton.elim j i]
    norm_num
  · intro p v hv
    rcases piece_cases hv with rfl | rfl
    · exact ⟨star v, fun _ h => (h (by norm_num)).elim, Matrix.one_mulVec _⟩
    · rw [star_zero]
      exact zero_in_columnSpace _ _
  · intro p q v u hv hu hn
    rcases piece_cases hv with rfl | rfl
    · rcases piece_cases hu with rfl | rfl
      · exact (hn rfl).elim
      · simp [pairing]
    · simp [pairing]
  · intro p v hv hn
    obtain rfl := (piece_cases hv).resolve_right hn
    have h : v 0 ≠ 0 := fun h => hn (funext fun i => Subsingleton.elim (0 : Fin 1) i ▸ h)
    simpa [pairing, Fin.sum_univ_one, Complex.star_def, Complex.mul_conj] using Complex.normSq_pos.mpr h

variable {X : Type} [TopologicalSpace X] {n s : ℕ} (M : ProjectiveModel X n)

/-- A constant polarized integral line of type (1,1). -/
def variation : Variation M 1 := constantVariation M 2 (fun _ => 1) 1 1 polarized

variable [IrreducibleSpace X] {M} {x : X}

/-- The identity comparison is permitted by the local regularity
conditions for a constant variation. -/
def patch (L : M.ImmersedPlot (whole X) x s) : (variation M).ArithmeticPatch L where
  i := x
  mem := Set.mem_univ x
  S := fun _ => 1
  frame := by
    refine ⟨fun _ _ => analyticAt_const, Eventually.of_forall fun _ => ⟨by simp, fun _ => rfl⟩, ?_⟩
    intro v j
    have hz : (fun i => tangent (fun _ : Vec s => (1 : Mat 1)) v i j) = 0 := by
      ext i
      simp [tangent]
    rw [hz]
    exact zero_in_columnSpace _ _
  c := fun _ => 1
  analytic := fun _ _ => analyticAt_const
  invertible := by simp
  deRham := by
    refine ⟨fun _ _ => 0, ?_, ?_, ?_⟩
    · intro i j
      simpa [Subsingleton.elim j i] using
        RegularOverAlgebraics.polynomial (z := M.chart L.j ∘ L.g) 1
    · intro k i j
      simpa using RegularOverAlgebraics.polynomial (z := M.chart L.j ∘ L.g) 0
    · refine Eventually.of_forall fun t a => ?_
      simp only [smul_zero, Finset.sum_const_zero, zero_mul, neg_zero]
      ext i j
      change fderiv ℂ (fun _ : Vec s => (1 : Mat 1) i j) t a = 0
      simp

/-- The identity patch fails the representative condition on any
source immersed at its initial point. -/
theorem not_hasRepresentatives (L : M.ImmersedPlot (whole X) x s) (hM : M.StableOverAlgebraics)
    (Z : Subvariety X) (T : M.ImmersedPlot Z x (Order.height Z).toNat) :
    ¬ (patch L).HasRepresentatives hM Z := by
  intro h
  obtain ⟨w, hv, hq, he, _, C, hp, _, _, hr⟩ :=
    (patch L).exists_chart_with_representatives hM Z T h
  exact (patch L).not_mem_closure_representative_of_identity hv hq C hp he (by decide)
    (by change (2 : ℤ) ≠ 0; decide) (Eventually.of_forall fun _ => rfl) hr

theorem stable_line : (AffineLine.model ∅).StableOverAlgebraics := by
  intro σ x
  refine ⟨AffineLine.of (σ (AffineLine.coord x)) (by simp), 1, one_ne_zero, ?_⟩
  rw [one_smul]
  funext i
  fin_cases i
  · exact (map_one σ).symm
  · rfl

/-- On the affine line all the chart, generic source and comparison
conditions can hold while the representative condition fails. -/
theorem affineLine_obstruction :
    let X := AffineLine.Space ∅
    let M := AffineLine.model ∅
    ∃ (x : X) (s : ℕ) (L : M.ImmersedPlot (whole X) x s) (w : Vec 2)
      (h : (patch L).Shift (L.q w)) (hq : AnalyticAt ℂ L.q w),
      let b := (patch L).frameChart h hq
      ∃ (he : M.arithmeticClosure {b.base 0} = (stable_line.envelope (whole X) : Set X))
        (d : ℕ) (C : Specialization.Chart ((patch L).lift w) d) (hp : b.RegularProjection C),
        C.Regular ∧ Nonempty (b.Source (whole X)) ∧
        Nonempty (DeRhamComparison C.g (b.θ ∘ C.g) (b.S ∘ b.π ∘ C.g)) ∧
        (0 : Vec d) ∉ closure {v | (b.restrict C hp he).Representative v} := by
  let M := AffineLine.model ∅
  let Z := whole (AffineLine.Space ∅)
  obtain ⟨x, _, ⟨L⟩⟩ := M.exists_immersedPlot Z
  let D := patch L
  obtain ⟨u, h, hq, _, he, hs, hp⟩ := (D.frequently_source L stable_line).exists
  let w := Variation.ArithmeticPatch.coords (L := L) L u
  obtain ⟨d, C, hc⟩ := Specialization.exists_regular_chart (D.lift w)
  refine ⟨x, _, L, w, h, hq, he, d, C, hp d C, hc, hs, D.comparison h hq C hc (hp d C), ?_⟩
  exact D.not_mem_closure_representative_of_identity h hq C (hp d C) he (by decide)
    (by change (2 : ℤ) ≠ 0; decide) (Eventually.of_forall fun _ => rfl)

end
end ZilberPink.Coordinates.WeightTwoLine
