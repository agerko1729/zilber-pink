import ZilberPink.BoundedClasses
import ZilberPink.LocalTensors

/-!
# Bounded integral classes in one marking

On a weight-zero variation finitely many lattice vectors suffice
near a plot center. Changing the marking preserves the classes
and their bound. Steps in either direction give the same pieces.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r d K : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {i : X}

theorem ClassStep.symm {p q : V.BoundedClass K} (h : V.ClassStep K p q) : V.ClassStep K q p := by
  rcases h with h | ⟨he, ht⟩
  · exact Or.inl ⟨h.1.symm, h.2.symm⟩
  right
  refine ⟨he.symm, ?_⟩
  have hq : p.x ∈ V.patch q.chart := he.symm ▸ q.mem
  rw [← he, ← ht, Matrix.mulVec_mulVec, ← Matrix.map_mul, V.cocycle _ _ _ _ p.mem hq p.mem,
    V.id_change _ _ p.mem]
  simp

theorem reverse_class_steps {p q : V.BoundedClass K} (h : Relation.ReflTransGen (V.ClassStep K) p q) :
    Relation.ReflTransGen (V.ClassStep K) q p := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.head h.symm

theorem BoundedClass.exists_rechart (p : V.BoundedClass K) (hi : p.x ∈ V.patch i) :
    ∃ q : V.BoundedClass K, q.x = p.x ∧ q.chart = i ∧ V.ClassStep K p q := by
  let A := (V.change i p.chart p.x).map (Int.castRingHom ℂ)
  have ha : FixedSpan.Integral A := fun j k => ⟨V.change i p.chart p.x j k, rfl⟩
  have hh : A.mulVec p.v ∈ piece V.label (V.H i p.x) 0 := by
    rw [← V.compatibility i p.chart p.x hi p.mem 0]
    exact ⟨p.v, p.hodge, rfl⟩
  have hb : (pairing (V.Q i) (A.mulVec p.v) (A.mulVec p.v)).re ≤ (K : ℝ) := by
    rw [V.isometry i p.chart p.x hi p.mem]
    exact p.bound
  exact ⟨⟨p.x, i, hi, A.mulVec p.v, p.integral.mulVec ha, hh, hb⟩, rfl, rfl, Or.inr ⟨rfl, rfl⟩⟩

variable (V)

theorem finite_classes_on_plot (hw : V.weight = 0) (K : ℕ) {f : Vec d → X}
    (hf : M.Plot f) (hi : f 0 ∈ V.patch i) :
    ∃ T : Finset (Vec r), ∀ᶠ t in 𝓝 (0 : Vec d),
      ∀ p : V.BoundedClass K, p.x = f t → p.chart = i → p.v ∈ T := by
  let P := ((V.Q i).map (algebraMap ℚ ℂ)).transpose
  let C := fun t => torusOperator V.weight V.label (V.H i (f t)) Complex.I
  let A := fun t => (P * C t)
  obtain ⟨ε, hε, hpatch, ha⟩ := V.exists_ball_torusOperator hf hi
  let U : Set (Vec d) := Metric.ball 0 ε
  have hc (j l : Fin r) : ContinuousOn (fun t => (P * C t) j l) U := by
    change ContinuousOn (fun t => ∑ b, P j b * C t b l) U
    apply continuousOn_finsetSum
    intro b _
    exact continuousOn_const.mul (ha Complex.I b l).continuousOn
  obtain ⟨T, _, hT⟩ := MetricCompact.finite_integral_near (A := A)
    (fun j l => hc j l 0 (Metric.mem_ball_self hε)) (weil_posDef (V.polarized i _ hi)) K
  rw [nhdsWithin_eq_nhds.mpr (Metric.ball_mem_nhds _ hε)] at hT
  refine ⟨T, ?_⟩
  filter_upwards [hT] with t ht p hx hj
  apply ht p.v p.integral
  have h := weil_piece (V.polarized p.chart p.x p.mem) p.hodge
  simp only [hw, mul_zero, sub_zero, zpow_zero, one_smul] at h
  change (dotProduct (star p.v) ((P * C t).mulVec p.v)).re ≤ K
  have he : (C t).mulVec p.v = p.v := by simpa only [C, hw, hx, hj] using h
  rw [← Matrix.mulVec_mulVec, he, p.integral.real,
    show P = ((V.Q p.chart).map (algebraMap ℚ ℂ)).transpose by rw [hj],
    Matrix.dotProduct_transpose_mulVec, ← pairing_eq_dotProduct]
  exact p.bound

end ZilberPink.Coordinates.Variation
