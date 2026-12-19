import ZilberPink.FFPeriodZero
import ZilberPink.FFSubsystemSum
import ZilberPink.AVOrthogonal

/-!
# Recognizing period-rank-zero subsystems by their spaces

The restricted torus action is locally constant in each
flat marking. It need not be the trivial action. Transport
of splitting frames on overlaps gives one set of labels
on the entire irreducible base.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (U : Submodule ℂ (Vec r))

/-- Conditions on a rational subspace of a weight-zero
variation in the given common coordinates. -/
structure FixedSpaceConditions : Prop where
  rational : ∀ (σ : ℂ ≃+* ℂ) v, v ∈ U → σ ∘ v ∈ U
  invariant : ∀ i j x (hi : x ∈ V.patch i) (hj : x ∈ V.patch j),
    MapsTo (V.transition hi hj).l.mulVec U U
  torus : ∀ i x, x ∈ V.patch i → ∀ z : ℂ, z ≠ 0 → MapsTo (torusOperator 0 V.label (V.H i x) z).mulVec U U
  local_eq : ∀ i x, x ∈ V.patch i → M.Near x (fun y => ∀ z : ℂ, z ≠ 0 → ∀ v ∈ U,
    (torusOperator 0 V.label (V.H i y) z).mulVec v = (torusOperator 0 V.label (V.H i x) z).mulVec v)

variable {V U} {E : IntegralEmbedding r s}

theorem FixedSpaceConditions.near_columns (h : V.FixedSpaceConditions E.space) {i x : X}
    (hi : x ∈ V.patch i) : M.Near x (fun y => ∀ z : ℂ, z ≠ 0 →
      torusOperator 0 V.label (V.H i y) z * E.A = torusOperator 0 V.label (V.H i x) z * E.A) := by
  refine (h.local_eq i x hi).mono fun _ he z hz => ?_
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact he z hz _ (E.mem_space v)

variable [IrreducibleSpace X]

theorem Subsystem.fixedSpaceConditions (D : V.Subsystem E) (hs : M.Smooth) (hp : D.variation.data.p (whole X) = 0) :
    V.FixedSpaceConditions E.space := by
  refine ⟨fun σ _ hv => E.space_map σ hv, D.invariant, ?_, ?_⟩
  · rintro i x hi z hz _ ⟨v, rfl⟩
    change (torusOperator 0 V.label (V.H i x) z).mulVec (E.A.mulVec v) ∈ E.space
    rw [Matrix.mulVec_mulVec, ← D.compatible i x hi z hz, ← Matrix.mulVec_mulVec]
    exact E.mem_space _
  · intro i x hi
    refine (D.variation.near_torusOperator_eq_of_period_zero hs hp (i := i) hi).mono ?_
    rintro y ⟨hy, he⟩ z hz _ ⟨v, rfl⟩
    change (torusOperator 0 V.label (V.H i y) z).mulVec (E.A.mulVec v) =
      (torusOperator 0 V.label (V.H i x) z).mulVec (E.A.mulVec v)
    have hh : torusOperator 0 D.label (D.H i y) z = torusOperator 0 D.label (D.H i x) z := he z
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← D.compatible i y hy z hz, ← D.compatible i x hi z hz, hh]

theorem FixedSpaceConditions.nonempty_subsystem (h : V.FixedSpaceConditions E.space) (hw : V.weight = 0) :
    Nonempty (V.Subsystem E) := by
  classical
  let c := Classical.arbitrary X
  obtain ⟨a, B, hB, hb⟩ := E.exists_frame (V.polarized c c (V.covers c)).basis (h.torus c c (V.covers c))
  let P := fun i x => ∃ C : Mat s, C.det ≠ 0 ∧ E.Compatible V.label (V.H i x) a C
  have hm (i j x) (hi : x ∈ V.patch i) (hj : x ∈ V.patch j) (hp : P j x) : P i x := by
    obtain ⟨C, hc, he⟩ := hp
    have ha := (near_chartQuotient_transition hi hj).self.2.2
    rw [hw] at ha
    exact E.move_frame (V.polarized j x hj).basis (V.polarized i x hi).basis hc he
      (V.transition hi hj).det_left_ne_zero (h.invariant i j x hi hj) ha
  have hn (x : X) : M.Near x (fun y => P y y ↔ P x x) := by
    refine ((V.openPatch x x (V.covers x)).and (h.near_columns (V.covers x))).mono ?_
    rintro y ⟨hy, he⟩
    have hi : P y y ↔ P x y := ⟨hm x y y hy (V.covers y), hm y x y (V.covers y) hy⟩
    rw [hi]
    constructor
    · rintro ⟨C, hc, hp⟩
      exact ⟨C, hc, fun z hz => (hp z hz).trans (he z hz)⟩
    · rintro ⟨C, hc, hp⟩
      exact ⟨C, hc, fun z hz => (hp z hz).trans (he z hz).symm⟩
  letI := M.pathConnected_points
  have hk : IsLocallyConstant (fun u : M.Points => P (M.value u) (M.value u)) := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun u => ?_
    exact (M.eventually_point_iff (M.value u) _).mpr ((hn _).mono fun _ he => propext he)
  have hp (i x : X) : ∃ C : Mat s, x ∈ V.patch i → C.det ≠ 0 ∧ E.Compatible V.label (V.H i x) a C := by
    by_cases hi : x ∈ V.patch i
    · have hx : P x x := (hk.apply_eq_of_preconnectedSpace (M.point c) (M.point x)).mp ⟨B, hB, hb⟩
      obtain ⟨C, hc⟩ := hm i x x hi (V.covers x) hx
      exact ⟨C, fun _ => hc⟩
    · exact ⟨0, fun hx => (hi hx).elim⟩
  choose H hH using hp
  exact ⟨⟨hw, a, H, fun i x hi => (hH i x hi).1, fun i x hi => (hH i x hi).2, h.invariant⟩⟩

theorem FixedSpaceConditions.period_zero (h : V.FixedSpaceConditions E.space) (D : V.Subsystem E) :
    D.variation.data.p (whole X) = 0 := by
  apply period_zero_of_flag_germs
  intro i d f hf _ hi
  have h₀ : f 0 ∈ V.patch i := hi
  filter_upwards [hf.eventually_of_near (h.near_columns h₀),
    hf.eventually_of_near (V.openPatch i (f 0) h₀)] with u he hu p
  let A := D.H i (f u)
  let B := D.H i (f 0)
  have ht (z : ℂ) (hz : z ≠ 0) : torusOperator 0 D.label A z = torusOperator 0 D.label B z := by
    have he' := (D.compatible i (f u) hu z hz).trans ((he z hz).trans (D.compatible i (f 0) h₀ z hz).symm)
    simpa only [← Matrix.mul_assoc, E.LA, Matrix.one_mul] using congrArg (E.L * ·) he'
  have hl : WeightZeroMap 1 D.label A D.label B := fun z hz => by rw [one_mul, mul_one, ht z hz]
  have hr : WeightZeroMap 1 D.label B D.label A := fun z hz => by rw [one_mul, mul_one, ht z hz]
  change step D.label A p = step D.label B p
  ext v
  constructor
  · intro hv
    simpa only [Matrix.one_mulVec] using hl.maps_step (D.basis _ _ hu) (D.basis _ _ h₀) p hv
  · intro hv
    simpa only [Matrix.one_mulVec] using hr.maps_step (D.basis _ _ h₀) (D.basis _ _ hu) p hv

theorem FixedSpaceConditions.exists_subsystem (h : V.FixedSpaceConditions U) (hw : V.weight = 0) :
    ∃ (s : ℕ) (E : IntegralEmbedding r s) (D : V.Subsystem E), E.space = U ∧ D.variation.data.p (whole X) = 0 := by
  obtain ⟨s, A, L, hl, he⟩ := exists_integral_embedding U h.rational
  let E : IntegralEmbedding r s := ⟨A, L, hl⟩
  change E.space = U at he
  rw [← he] at h
  obtain ⟨D⟩ := h.nonempty_subsystem hw
  exact ⟨s, E, D, he, h.period_zero D⟩

end ZilberPink.Coordinates.Variation
