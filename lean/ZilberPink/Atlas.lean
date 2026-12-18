import ZilberPink.RankTransport

/-!
# Change of charts in the integral atlas

The point-group and domain tests do not depend on the choice of
the chart at a point. In particular the special use of the chart
centered at the point in `Variation.data` has no effect.
-/

namespace ZilberPink.Coordinates

variable {r : ℕ} {a b : Fin r → ℤ} {B C : Mat r}

theorem piece_le_step {p q : ℤ} (h : p ≤ q) : piece b C q ⊆ step b C p := by
  rintro v ⟨u, hu, rfl⟩
  refine ⟨u, fun i hi => hu i ?_, rfl⟩
  intro he
  change b i = q at he
  exact hi (show p ≤ b i from he.symm ▸ h)

namespace RationalChange

variable (e : RationalChange r)

theorem maps_step (hC : C.det ≠ 0) (hm : ∀ p, e.l.mulVec '' piece a B p = piece b C p)
    (p : ℤ) : Set.MapsTo e.l.mulVec (step a B p) (step b C p) := by
  rintro _ ⟨u, hu, rfl⟩
  have hc := isUnit_iff_ne_zero.mpr hC
  apply (mem_step_iff b C hc _ _).mpr
  intro i hi
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  change (∑ j, (C⁻¹ * e.l * B) i j * u j) = 0
  apply Finset.sum_eq_zero
  intro j _
  by_cases hj : p ≤ a j
  · have he : e.l.mulVec (fun k => B k j) ∈ piece b C (a j) := by
      rw [← hm]
      exact ⟨_, column_in_piece a B j, rfl⟩
    have h := (mem_step_iff b C hc _ _).mp (piece_le_step hj he) i hi
    rw [Matrix.mulVec_mulVec] at h
    change (C⁻¹ * e.l * B) i j = 0 at h
    rw [h, zero_mul]
  · rw [hu j hj, mul_zero]

theorem step_image (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (hm : ∀ p, e.l.mulVec '' piece a B p = piece b C p) (p : ℤ) :
    e.l.mulVec '' step a B p = step b C p := by
  apply Set.Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact e.maps_step hC hm p hx
  · intro x hx
    refine ⟨e.v.mulVec x, e.reverse.maps_step hB (fun q => e.reverse_image (hm q)) p hx, ?_⟩
    rw [Matrix.mulVec_mulVec, e.lv, Matrix.one_mulVec]

end RationalChange

namespace Variation
variable {X : Type*} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) {i j x : X}

/-- Use the cocycle in both orders to give the rational inverse. -/
noncomputable def transition (hi : x ∈ V.patch i) (hj : x ∈ V.patch j) : RationalChange r where
  l := (V.change i j x).map (Int.castRingHom ℂ)
  v := (V.change j i x).map (Int.castRingHom ℂ)
  lv := by rw [← Matrix.map_mul, V.cocycle i j i x hi hj hi, V.id_change i x hi]; simp
  vl := by rw [← Matrix.map_mul, V.cocycle j i j x hj hi hj, V.id_change j x hj]; simp
  l_rat k t := ⟨V.change i j x k t, by simp⟩
  v_rat k t := ⟨V.change j i x k t, by simp⟩

theorem chart_group_test (hi : x ∈ V.patch i) (hj : x ∈ V.patch j) (k : ℕ) :
    independentMod k (lie (pointGroup V.weight V.label (V.H j x))) {0} ↔
    independentMod k (lie (pointGroup V.weight V.label (V.H i x))) {0} :=
  (V.transition hi hj).group_rank (V.compatibility i j x hi hj)

theorem chart_domain_test (hi : x ∈ V.patch i) (hj : x ∈ V.patch j) (k : ℕ) :
    independentMod k (lie (pointGroup V.weight V.label (V.H j x))) (parabolic V.label (V.H j x)) ↔
    independentMod k (lie (pointGroup V.weight V.label (V.H i x))) (parabolic V.label (V.H i x)) :=
  (V.transition hi hj).domain_rank (V.compatibility i j x hi hj)
    ((V.transition hi hj).step_image (V.polarized j x hj).basis (V.polarized i x hi).basis
      (V.compatibility i j x hi hj))

end Variation

/-- The splitting may vary by rational changes of basis between any
two points. No simultaneous choice of the changes is required. -/
theorem conclusion_of_rational_markings {X : Type} [TopologicalSpace X]
    [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
    (hs : M.Smooth)
    (h : ∀ x y, ∃ e : RationalChange r,
      ∀ p, e.l.mulVec '' piece V.label (V.H x x) p = piece V.label (V.H y y) p)
    (A : Set X) : LocusConclusion V.data A := by
  apply conclusion_of_constant_point_tests V hs _ A
  intro x y k ht
  obtain ⟨e, he⟩ := h x y
  exact (e.group_rank he).mp ht

end ZilberPink.Coordinates
