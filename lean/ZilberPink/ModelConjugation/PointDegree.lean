import ZilberPink.ModelConjugation.AbsoluteDegree
import ZilberPink.AALCurveProjection
import ZilberPink.IntrinsicDetector
import ZilberPink.PointWitnessInput
import ZilberPink.GradingProjectorMarkLie
import ZilberPink.MeasuredDetectorHeight
import ZilberPink.PointBounds.Comparison

/-!
# Sampling one arithmetic member outside one closed exceptional set

Integer hyperplanes suffice. The choice of section can vary with
the member and with the excluded set. The degree bound does not.
-/

namespace ZilberPink.Coordinates.ModelConjugation

open Set LinearDegree ConjugateCount
open private planes_mem from ZilberPink.ModelConjugation.Degree
noncomputable section

private theorem integer_rows {m n : ℕ} {p : LinearDegree.Pol m n} (hp : p ≠ 0) :
    ∃ u : Rows m n, (∀ σ : ℂ ≃+* ℂ, σ ∘ u = u) ∧ MvPolynomial.eval u p ≠ 0 := by
  classical
  by_contra! h
  apply hp
  let e : Fin (p.totalDegree + 1) ↪ ℂ := ⟨fun k => k.val, fun _ _ h => Fin.ext (Nat.cast_injective h)⟩
  apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset p (fun _ => Finset.univ.map e)
  · intro i
    simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin]
    exact Nat.lt_succ_of_le (MvPolynomial.degreeOf_le_totalDegree p i)
  intro u hu
  apply h u
  intro σ
  funext i
  obtain ⟨j, _, he⟩ := Finset.mem_map.mp (hu i)
  change σ (u i) = u i
  rw [← he]
  exact map_natCast σ j.val

theorem small_algebraic_samples {B : ModelObj} (ha : B.M.StableOverAlgebraics)
    (S : Finset ℂ) (hS : ∀ σ, Fix σ S → Nonempty (Action B σ)) :
    ∃ C : ℕ, ∀ Z : Subvariety B.X, Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) →
      (orbit B S Z).Finite → ∀ D : Set B.X, IsClosed D → ¬ (Z : Set B.X) ⊆ D →
        ∃ x ∈ (Z : Set B.X) \ D, B.M.AlgebraicPoint x ∧
          ∀ j, B.M.rep x j ≠ 0 → relDegree ∅ (B.M.chart j x) ≤ C * totalDegree B S Z := by
  classical
  obtain ⟨C, hC⟩ := absolute_degree_retained S
  refine ⟨C, fun Z hZ ho D hD hn => ?_⟩
  obtain ⟨p, hp, hp'⟩ := (degree_spec B Z).1
  obtain ⟨q, hq, hq'⟩ := degree_on_open B Z hD hn
  obtain ⟨u, hu, hpq⟩ := integer_rows (mul_ne_zero hp hq)
  rw [map_mul, mul_ne_zero_iff] at hpq
  let K := (Z : Set B.X) ∩ planes B u
  obtain ⟨hf, hk⟩ := hp' u hpq.1
  obtain ⟨hg, hh⟩ := hq' u hpq.2
  obtain ⟨x, hx, hxu⟩ := (ncard_pos hg).mp (hh.symm ▸ (degree_spec B Z).2)
  have hact (σ : ℂ ≃+* ℂ) (A : Action B σ) (y : B.X) :
      A.e y ∈ planes B u ↔ y ∈ planes B u := by
    have h := planes_mem A u y
    rwa [hu σ] at h
  have hxa : B.M.AlgebraicPoint x := by
    apply ha.algebraicPoint_of_finite_orbit
    apply hf.subset
    rintro _ ⟨σ, rfl⟩
    let A : Action B σ.toRingEquiv := ⟨ha.act σ, ha.act_spec σ⟩
    exact ⟨(ha.image_eq_of_definedOverAlgebraics hZ σ).le (mem_image_of_mem _ hx.1),
      (hact _ A x).mpr hxu⟩
  let O := orbit B S Z
  letI : Fintype O := ho.fintype
  let T := fun W : O => (W.val : Set B.X) ∩ planes B u
  have ht (W : O) : (T W).Finite ∧ (T W).ncard = degree B Z := by
    obtain ⟨σ, _, A, hA⟩ := W.property
    have he : T W = A.e '' K := by
      ext y
      obtain ⟨z, rfl⟩ := A.e.surjective y
      change (A.e z ∈ (W.val : Set B.X) ∧ A.e z ∈ planes B u) ↔ A.e z ∈ A.e '' K
      rw [← hA, A.mem, hact, A.e.injective.mem_set_image]
      rfl
    rw [he]
    exact ⟨hf.image _, (ncard_image_of_injective _ A.e.injective).trans hk⟩
  have hT : (⋃ W, T W).Finite := finite_iUnion fun W => (ht W).1
  have hN : (⋃ W, T W).ncard ≤ totalDegree B S Z := by
    apply (ncard_iUnion_le_of_fintype T).trans_eq
    simp only [(ht _).2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
    rfl
  refine ⟨x, hx, hxa, fun j hj => ?_⟩
  let R := tupleOrbit (S : Set ℂ) (B.M.chart j x)
  have hr : R ⊆ B.M.chart j '' (⋃ W, T W) := by
    rintro _ ⟨σ, hσ, rfl⟩
    obtain ⟨A⟩ := hS σ hσ
    let W : O := ⟨A.var Z, σ, hσ, A, rfl⟩
    exact ⟨A.e x, mem_iUnion_of_mem W ⟨(A.mem Z x).mpr hx.1, (hact σ A x).mpr hxu⟩, A.chart j x⟩
  have he : R.ncard = relDegree S (B.M.chart j x) :=
    (relDegree_orbit_of_countable ((hT.image _).subset hr).countable).2
  apply (hC _ _ (ha.chart_algebraic hxa hj)).trans
  rw [← he]
  exact Nat.mul_le_mul_left _ ((ncard_le_ncard hr (hT.image _)).trans ((ncard_image_le hT).trans hN))

end
end ZilberPink.Coordinates.ModelConjugation

/-!
## Bounding a containing Mumford–Tate group in one fiber

The test uses the fixed marking and polarization at the point.
The auxiliary frame need not be a value of the period map. A
larger group is allowed so that a nongeneric point can represent
a positive-dimensional member.
-/

namespace ZilberPink.Coordinates.PointGroupHeight

open Set Tensor Module PointSeparator
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

/-- The frame has the same labels and polarization as the given
fiber. Its group contains the point group and has dimension at
most g. Its integral Hodge spaces satisfy the length bound H. -/
def At (x : B.X) (g H : ℕ) : Prop :=
  ∃ (A : Mat r) (hA : Polarized V.weight V.label (V.Q x) A),
    V.markedGroup x x ⊆ pointGroup V.weight V.label A ∧
    finrank ℂ (lieSpace (rational_pointGroup V.weight V.label A hA.basis)) ≤ g ∧
    LengthBound V.weight V.label (V.Q x) A H

variable {V} {x : B.X} {H K g s : ℕ}

theorem At.mono (h : At V x g H) (hg : g ≤ s) (hk : H ≤ K) : At V x s K := by
  obtain ⟨A, hA, ht, hd, hl⟩ := h
  exact ⟨A, hA, ht, hd.trans hg, hl.1.trans hk, fun j hj p => (hl.2 j hj p).mono hk⟩

private theorem chart_length {y : B.X} (hi : y ∈ V.patch x) :
    LengthBound V.weight V.label (V.Q x) (V.H x y) H ↔
      LengthBound V.weight V.label (V.Q y) (V.H y y) H := by
  let e := V.transition hi (V.covers y)
  have he : e.act '' V.markedGroup y y = V.markedGroup x y :=
    e.pointGroup_eq (V.compatibility x y y hi (V.covers y))
  have hp := V.isometry x y y hi (V.covers y)
  have hB := (V.polarized y y (V.covers y)).of_rational_isometry (V.polarized x y hi) e hp
  have hg : pointGroup V.weight V.label (e.l * V.H y y) = V.markedGroup x y :=
    (e.pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm)).symm.trans he
  rw [← lengthBound_transport_iff e (V.transition_integral hi (V.covers y)) hp H]
  exact ⟨fun h => h.of_group_eq (V.polarized x y hi) hB hg.symm,
    fun h => h.of_group_eq hB (V.polarized x y hi) hg⟩

variable (V)

theorem at_of_member {Z : Subvariety B.X} (hx : x ∈ (Z : Set B.X)) :
    At V x (V.data.g Z) (V.intrinsicHeight Z) := by
  obtain ⟨y, hy, hi, _, hsub, hm, _⟩ :=
    V.exists_max_group_near_smooth B.smooth hx (V.covers x) (V.openPatch x x (V.covers x))
  refine ⟨V.H x y, V.polarized x y hi, hsub, ((V.chart_finrank hi).symm.trans hm).le, ?_⟩
  exact (chart_length hi).mpr ((V.intrinsicBound_iff B.smooth hy hm _).mp (V.intrinsicHeight_spec Z))

private theorem detectors (H : ℕ) :
    ∃ (F : Finset (ℕ × ℕ)) (M : ℝ), ∀ (x : B.X) (A : Mat r),
      Polarized V.weight V.label (V.Q x) A → LengthBound V.weight V.label (V.Q x) A H →
        ∃ D : LineDetector (pointGroup V.weight V.label A),
          (D.m, D.k) ∈ F ∧ (pair D.m D.k (V.Q x) D.v D.v).re ≤ M := by
  let t := basisFormats r (MatrixWords.characterDegree V.weight V.label)
  let c := fun j => Fintype.card (Word r t.1 j)
  let C := (Finset.range (t.2 + 1)).sup c
  refine ⟨(Finset.range (3 * t.2 + 1)).image (fun j => (t.1, j)), C * (H:ℝ)^2, fun x A hA hH => ?_⟩
  obtain ⟨D, hm, hk⟩ := exists_detector_in_basisFormats (w := V.weight) (a := V.label) hA.basis
  change D.m = t.1 at hm
  change D.k ≤ t.2 at hk
  obtain ⟨d, hm', hk', hd⟩ := D.of_pairBound hA (H := H) (fun p => by rw [hm];exact hH.2 D.k hk p)
  have hc : Fintype.card (Word r D.m D.k) ≤ C := by
    rw [hm]
    exact Finset.le_sup (f := c) (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  refine ⟨d, Finset.mem_image.mpr ⟨d.k, Finset.mem_range.mpr (by omega), ?_⟩,
    hd.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (sq_nonneg _))⟩
  exact Prod.ext (hm'.trans hm).symm rfl

/-- For fixed H, all the short tensors that fail to persist on
the member are confined to one proper closed subset. At points
outside it the dimension cap forces equality of the auxiliary
group with a nearby maximal group. -/
theorem member_outside (Z : Subvariety B.X) (H : ℕ) :
    ∃ E : Set B.X, IsClosed E ∧ ¬ (Z : Set B.X) ⊆ E ∧
      ∀ x ∈ (Z : Set B.X) \ E, At V x (V.data.g Z) H → V.intrinsicHeight Z ≤ H := by
  obtain ⟨F, M, hF⟩ := detectors V H
  obtain ⟨E, hE, hn, he⟩ := PointWitness.nonDenseIn V Z F M
  refine ⟨E, hE, hn, ?_⟩
  rintro x ⟨hx, ho⟩ ⟨A, hA, hsub, hg, hl⟩
  obtain ⟨D, hD, hm⟩ := hF x A hA hl
  have hG : stabilizer D.v = pointGroup V.weight V.label A := Set.ext fun T => (D.detects T).symm
  have hT : hodgeTorus V.weight V.label (V.H x x) ⊆ stabilizer D.v := by
    rw [hG]
    exact (torus_le_pointGroup _ _ _).trans hsub
  obtain ⟨p, hv⟩ := (torus_iff (V.polarized x x (V.covers x)) D.integral D.ne).mp hT
  have hp : B.M.Near x (fun y => y ∈ (Z : Set B.X) → Balanced V.weight V.label (V.H x y) D.v) := by
    by_contra ht
    exact ho (he x hx ⟨D.m, D.k, p, D.v, hD, hv, D.ne, ht, hm⟩)
  obtain ⟨y, hy, hi, ht, _, hmy, _⟩ := V.exists_max_group_near_smooth B.smooth hx (V.covers x) hp
  have hB := V.polarized x y hi
  have hle : V.markedGroup x y ⊆ pointGroup V.weight V.label A := by
    apply pointGroup_le _ _ _ (rational_pointGroup _ _ _ hA.basis)
    rw [← hG]
    exact (torus_iff hB D.integral D.ne).mpr ⟨p, hv.1, ht hy, hv.2.2⟩
  have hdim := (V.chart_finrank hi).symm.trans hmy
  have hfin := Submodule.finrank_mono (lieSpace_mono (V.markedGroup_rational hi)
    (rational_pointGroup V.weight V.label A hA.basis) hle)
  have eq := pointGroup_eq_of_finrank_eq hB.basis hA.basis hle (le_antisymm hfin (hg.trans_eq hdim.symm))
  exact V.intrinsicHeight_le Z ⟨y, hy, hmy, (chart_length hi).mp (hl.of_group_eq hA hB eq.symm)⟩

end
end ZilberPink.Coordinates.PointGroupHeight

/-!
## Polynomial bounds in the degree of an algebraic point

The rank strata tell which containing groups may be used in the
point estimate. No height or field degree of a positive-dimensional
member occurs in that estimate.
-/

namespace ZilberPink.Coordinates.PointGroupHeight

open Set LinearDegree ModelConjugation RationalAdvance ConjugateCount
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

def rankLocus (O : Set (Subvariety B.X)) (g : ℕ) : Set B.X :=
  locus {Z ∈ O | V.data.g Z ≤ g}

/-- Use one nonzero projective chart. The height belongs to a
polarized frame whose group contains the group at the point. -/
def PolynomialBound (O : Set (Subvariety B.X)) : Prop :=
  ∃ a k : ℕ, ∀ (g : ℕ) (x : B.X), B.M.AlgebraicPoint x → x ∈ rankLocus V O g →
    ∃ j, B.M.rep x j ≠ 0 ∧ At V x g (a * (1 + relDegree ∅ (B.M.chart j x))^k)

variable {V} {O : Set (Subvariety B.X)}

theorem PolynomialBound.of_finite (h : O.Finite) : PolynomialBound V O := by
  obtain ⟨a, ha⟩ := (h.image V.intrinsicHeight).bddAbove
  refine ⟨a, 0, fun g x _ hx => ?_⟩
  obtain ⟨Z, ⟨hZ, hg⟩, hx⟩ := mem_iUnion₂.mp hx
  obtain ⟨j, hj⟩ := Segre.exists_nonzero (B.M.nonzero x)
  refine ⟨j, hj, (at_of_member V hx).mono hg ?_⟩
  simpa only [pow_zero, mul_one] using ha (mem_image_of_mem _ hZ)

/-- Fix the sample degree budget before excluding any closed set.
A bounded tensor that fails to persist gives a single closed
exception on the member. The integer cut avoids only this set. -/
theorem finite_iff_polynomial (ho : OrbitCriterion V O) (ha : B.M.StableOverAlgebraics)
    (hd : ∀ Z ∈ O, Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X)) :
    O.Finite ↔ PolynomialBound V O := by
  refine ⟨PolynomialBound.of_finite, ?_⟩
  rintro ⟨a, k, hk⟩
  obtain ⟨S, hS⟩ := ho
  obtain ⟨hs, hf, he⟩ := hS S Subset.rfl
  obtain ⟨C, hC⟩ := small_algebraic_samples ha S hs
  have ht (Z : Subvariety B.X) (hZ : Z ∈ O) :
      V.intrinsicHeight Z ≤ a * (1 + C)^k * (1 + totalDegree B S Z)^k := by
    let H := a * (1 + C * totalDegree B S Z)^k
    obtain ⟨E, hE, hn, hm⟩ := member_outside V Z H
    obtain ⟨x, hx, hxa, hX⟩ := hC Z (hd Z hZ) (hf Z hZ).1 E hE hn
    obtain ⟨j, hj, hu⟩ := hk (V.data.g Z) x hxa (mem_iUnion₂.mpr ⟨Z, ⟨hZ, le_rfl⟩, hx.1⟩)
    have hb : a * (1 + relDegree ∅ (B.M.chart j x))^k ≤ H :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left (hX j hj) 1) k)
    apply (hm x hx (hu.mono le_rfl hb)).trans
    unfold H
    rw [mul_assoc, ← mul_pow]
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    rw [add_mul, one_mul, mul_add, mul_one]
    omega
  obtain ⟨c, hc⟩ := lieDenominator_le_intrinsicHeight (B := B) V
  let t := 9 * (r * r)
  apply he.mpr
  refine ⟨c * (a * (1 + C)^k)^t, k * t, fun Z hZ => ?_⟩
  calc
    _ ≤ c * V.intrinsicHeight Z ^ t := hc Z
    _ ≤ c * (a * (1 + C)^k * (1 + totalDegree B S Z)^k)^t := by gcongr;exact ht Z hZ
    _ = _ := by rw [mul_pow, ← pow_mul, mul_assoc]

theorem arithmetic_input_iff_points (hi : DomainInvariant (B := B) V)
    (ha : B.M.StableOverAlgebraics) (hs : V.ArithmeticSpecials (B := B))
    (Y : Subvariety B.X) (hy : Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X)) :
    (optima V.data.e (inside (Y : Set B.X))).Finite ↔
      PolynomialBound V (optima V.data.e (inside (Y : Set B.X))) := by
  apply finite_iff_polynomial (hi.optimal_orbits Y.isClosed) ha
  rw [← CodimensionTest.arithmetic_optima ha hs hy]
  exact fun _ h => h.1.2

theorem absolute_iff_points (hi : DomainInvariant (B := B) V)
    (ha : B.M.StableOverAlgebraics) (hs : V.ArithmeticSpecials (B := B))
    (Y : Subvariety B.X) (hy : Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X)) :
    AbsolutePolynomialBound B (optima V.data.e (inside (Y : Set B.X))) (lieDenominator V) ↔
      PolynomialBound V (optima V.data.e (inside (Y : Set B.X))) :=
  (hi.arithmetic_input_iff_degree ha hs Y hy).symm.trans (arithmetic_input_iff_points hi ha hs Y hy)

end
end ZilberPink.Coordinates.PointGroupHeight

/-!
## Projector denominators of containing groups

Under the dimension cap of the point group itself, the flag
height is precisely the point intrinsic height.
-/

namespace ZilberPink.Coordinates.PointGroupHeight

open Set Matrix Tensor Module ModelConjugation RationalAdvance EndHodge GradingProjector ConjugateCount
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

theorem at_point_iff (x : B.X) (H : ℕ) : At V x (V.dimPointLie x) H ↔ V.intrinsicHeight (point x) ≤ H := by
  obtain ⟨t, ht, hm⟩ := (V.group_isGreatest (point x)).1
  have hg : V.dimPointLie x = V.data.g (point x) := (show t = x from ht) ▸ hm
  constructor
  · rintro ⟨A, hA, hsub, hd, hl⟩
    have hB := V.polarized x x (V.covers x)
    have hle := Submodule.finrank_mono (lieSpace_mono (V.markedGroup_rational (V.covers x))
      (rational_pointGroup V.weight V.label A hA.basis) hsub)
    have he := pointGroup_eq_of_finrank_eq hB.basis hA.basis hsub (le_antisymm hle hd)
    exact V.intrinsicHeight_le _ ⟨x, rfl, hg, hl.of_group_eq hA hB he.symm⟩
  intro h
  exact (at_of_member V (Z := point x) (mem_singleton _)).mono hg.symm.le h

private def Denominator {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {A : Mat r} (hA : Polarized w a Q A) (N : ℕ) : Prop :=
  ∃ (P : Projector (form Q) (subspace (lieSpace (rational_pointGroup w a A hA.basis))))
    (d : ℤ), d ≠ 0 ∧ FixedSpan.Integral ((d:ℂ) • P.val) ∧ d.natAbs ≤ N

private theorem denominator_transport {w : ℤ} {a : Fin r → ℤ} {A D : Mat r}
    {Q Q' : Matrix (Fin r) (Fin r) ℚ} (hA : Polarized w a Q A) (hD : Polarized w a Q' D)
    {e : RationalChange r} (hi : e.integral) (hq : ∀ u v, pairing Q' (e.l.mulVec u) (e.l.mulVec v) = pairing Q u v)
    (he : e.act '' pointGroup w a A = pointGroup w a D) (N : ℕ) : Denominator hA N ↔ Denominator hD N := by
  have step {P Q : Matrix (Fin r) (Fin r) ℚ} {C F : Mat r} (hC : Polarized w a P C) (hF : Polarized w a Q F)
      (f : RationalChange r) (hf : f.integral) (hP : ∀ u v, pairing Q (f.l.mulVec u) (f.l.mulVec v) = pairing P u v)
      (hh : f.act '' pointGroup w a C = pointGroup w a F) : Denominator hC N → Denominator hF N := by
    rintro ⟨K, d, hd, hK, hN⟩
    have heq : f.act '' (lieSpace (rational_pointGroup w a C hC.basis) : Set (Mat r)) =
        (lieSpace (rational_pointGroup w a F hF.basis) : Set (Mat r)) := by
      have h : MapsTo f.reverse.act (pointGroup w a F) (pointGroup w a C) := by
        rw [← hh]
        rintro _ ⟨T, hT, rfl⟩
        rwa [f.reverse_act]
      refine subset_antisymm (image_subset_iff.mpr (f.maps_lie (image_subset_iff.mp hh.le))) ?_
      exact fun T hT => ⟨_, f.reverse.maps_lie h hT, f.act_reverse T⟩
    obtain ⟨K', _, hk⟩ := K.exists_marked hf hC.nondegenerate hF.nondegenerate hP heq
    exact ⟨K', d, hd, hk d hK, hN⟩
  refine ⟨step hA hD e hi hq he, step hD hA e.reverse ⟨hi.2, hi.1⟩ ?_ ?_⟩
  · intro u v
    change pairing Q (e.v.mulVec u) (e.v.mulVec v) = _
    rw [← hq, mulVec_mulVec, mulVec_mulVec, e.lv, one_mulVec, one_mulVec]
  · rw [← he, image_image]
    simp only [e.reverse_act, image_id']

def ProjectorAt (x : B.X) (g N : ℕ) : Prop :=
  ∃ (A : Mat r) (hA : Polarized V.weight V.label (V.Q x) A),
    V.markedGroup x x ⊆ pointGroup V.weight V.label A ∧
    finrank ℂ (lieSpace (rational_pointGroup V.weight V.label A hA.basis)) ≤ g ∧
    ∃ (P : Projector (form (V.Q x)) (subspace (lieSpace (rational_pointGroup V.weight V.label A hA.basis))))
      (d : ℤ), d ≠ 0 ∧ FixedSpan.Integral ((d:ℂ) • P.val) ∧ d.natAbs ≤ N

theorem polynomial_comparison :
    ∃ C t D u : ℕ, (∀ x g H, At V x g H → ProjectorAt V x g (C * H^t)) ∧
      (∀ x g N, ProjectorAt V x g N → At V x g (D * N^u)) := by
  letI := B.M.pathConnected_points
  let z := Classical.arbitrary B.X
  let t := 9 * (r * r)
  let u := intrinsicExponent V.weight V.label
  obtain ⟨C, hC⟩ := denominator_of_length V.weight V.label (V.Q z)
  obtain ⟨D, hD⟩ := length_of_denominator V.weight V.label (V.Q z)
  have hd (x : B.X) (A : Mat r) (hA : Polarized V.weight V.label (V.Q x) A) :
      (∀ H, LengthBound V.weight V.label (V.Q x) A H → Denominator hA (C * H^t)) ∧
      (∀ N, Denominator hA N → LengthBound V.weight V.label (V.Q x) A (D * N^u)) := by
    let γ := PathConnectedSpace.somePath (B.M.point x) (B.M.point z)
    let e := V.transportChange γ
    have hi := V.transportChange_integral γ
    have hq := V.transportChange_isometry γ
    have hF := hA.of_rational_isometry (V.polarized z z (V.covers z)) e hq
    have he : e.act '' pointGroup V.weight V.label A = pointGroup V.weight V.label (e.l * A) :=
      e.pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm)
    have hden := denominator_transport hA hF hi hq he
    constructor
    · intro H hl
      apply (hden _).mpr
      let G := rational_pointGroup V.weight V.label _ hF.basis
      obtain ⟨P, _⟩ := exists_projector_lie hF (GradingLie.rational_lie G) (GradingLie.closed_lie G)
        (grade_mem_lie _ _ _ hF.basis)
      exact ⟨P, hC hF (hl.transport e hi hq) P⟩
    intro N hN
    obtain ⟨P, d, hn, hp, hb⟩ := (hden _).mp hN
    have hl := (lengthBound_transport_iff e hi hq _).mp (hD hF P d hn hp)
    have hg : D * d.natAbs ^ u ≤ D * N^u := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)
    exact ⟨hl.1.trans hg, fun j hj p => (hl.2 j hj p).mono hg⟩
  refine ⟨C, t, D, u, ?_, ?_⟩
  · rintro x g H ⟨A, hA, hs, hg, hl⟩
    exact ⟨A, hA, hs, hg, (hd x A hA).1 H hl⟩
  rintro x g N ⟨A, hA, hs, hg, hl⟩
  exact ⟨A, hA, hs, hg, (hd x A hA).2 N hl⟩

def PolynomialProjectors (O : Set (Subvariety B.X)) : Prop :=
  ∃ a k : ℕ, ∀ (g : ℕ) (x : B.X), B.M.AlgebraicPoint x → x ∈ rankLocus V O g →
    ∃ j, B.M.rep x j ≠ 0 ∧ ProjectorAt V x g (a * (1 + relDegree ∅ (B.M.chart j x))^k)

theorem polynomial_iff_projectors (O : Set (Subvariety B.X)) :
    PolynomialBound V O ↔ PolynomialProjectors V O := by
  obtain ⟨C, t, D, u, hC, hD⟩ := polynomial_comparison V
  constructor
  · rintro ⟨a, k, h⟩
    refine ⟨C * a^t, k * t, fun g x ha hx => ?_⟩
    obtain ⟨j, hj, hu⟩ := h g x ha hx
    refine ⟨j, hj, ?_⟩
    simpa only [mul_pow, ← pow_mul, mul_assoc] using hC x g _ hu
  rintro ⟨a, k, h⟩
  refine ⟨D * a^u, k * u, fun g x ha hx => ?_⟩
  obtain ⟨j, hj, ht⟩ := h g x ha hx
  refine ⟨j, hj, ?_⟩
  simpa only [mul_pow, ← pow_mul, mul_assoc] using hD x g _ ht

end
end ZilberPink.Coordinates.PointGroupHeight
