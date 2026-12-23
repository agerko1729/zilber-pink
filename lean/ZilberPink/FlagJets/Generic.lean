import ZilberPink.FlagJets.Preservation
import ZilberPink.BKUCrossLine
import ZilberPink.FlagJets.Monodromy

/-!
# A uniform polynomial arc for the generic Hodge group and monodromy Lie algebra

## A local filtration test for a rational Lie space

When the space contains the grading at the center, it contains a nearby
grading precisely when its projector preserves the endomorphism filtration.
Indeed the projector condition puts the point group inside the normalizer.
Nearby flags satisfying this containment lie in the same real orbit.
-/

namespace ZilberPink.Coordinates

open Set Matrix EndHodge GradingProjector
noncomputable section
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {B D T : Mat r}

private theorem grade_intertwines (hB : Polarized w a Q B) (hD : Polarized w a Q D)
    (hr : T.map (starRingEnd ℂ) = T) (hf : ∀ p, T.mulVec '' step a B p = step a D p) :
    grade w a D * T = T * grade w a B := by
  apply WeilHarmonic.matrix_eq_of_piece (a := a) hB.basis
  intro p v hv
  have hs : star (T.mulVec v) = T.mulVec (star v) := by
    funext i
    simpa only [hr] using (starRingEnd ℂ).map_mulVec T v i
  have hh : T.mulVec v ∈ piece a D p := by
    rw [hB.piece_iff_steps] at hv
    rw [hD.piece_iff_steps, hs, ← hf, ← hf]
    exact ⟨mem_image_of_mem _ hv.1, mem_image_of_mem _ hv.2⟩
  rw [← mulVec_mulVec, ← mulVec_mulVec, grade_piece w hD.basis hh,
    grade_piece w hB.basis hv, mulVec_smul]

private theorem projector_test {U : Submodule ℂ (Vec r)} (P : Projector Q U)
    (hB : Polarized 0 a Q B) :
    P.val ∈ parabolicSpace a B ↔ ∀ z ≠ 0, Commute P.val (torusOperator 0 a B z) := by
  have he : star (pack P.val) = pack P.val :=
    congrArg pack (P.rational (starRingAut (R := ℂ)))
  have h := EndHodge.polarized hB
  rw [← balanced_vector hB one_ne_zero P.val, vector, one_smul, balanced_single h.basis,
    h.piece_iff_steps, sub_zero, he, and_self, step_iff hB.basis, unpack_pack, endFiltration_zero]
  rfl

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {m : ℕ}
    {M : ProjectiveModel X m} (V : Variation M r) {i x : X} {R : Submodule ℂ (Mat r)}

theorem Variation.near_grade_iff_parabolic (hs : M.Smooth) (hi : x ∈ V.patch i)
    (hr : RationalSpace R) (hc : GradingLie.Closed R) (ha : grade V.weight V.label (V.H i x) ∈ R)
    (P : Projector (form (V.Q i)) (subspace R)) :
    M.Near x (fun y => grade V.weight V.label (V.H i y) ∈ R ↔
      P.val ∈ parabolicSpace V.endomorphisms.label (V.endomorphisms.H i y)) := by
  have hx := V.polarized i x hi
  have hn := V.near_real_orbit_of_subset hs hi (rational_normalizer hr)
    (GradingLie.point_normalizes hx.basis hr hc ha)
  refine ((V.openPatch i x hi).and hn).mono fun y ⟨hy, ho⟩ => ?_
  have hb := V.polarized i y hy
  have he := projector_test P (EndHodge.polarized hb)
  refine ⟨fun h => he.mpr (P.commute hb hr hc h), fun h => ?_⟩
  obtain ⟨_, T, hT, hf⟩ := ho (P.normalized hr hb.basis (he.mp h))
  obtain ⟨ht, ht'⟩ := JoinedIn.target_mem hT
  have hg := grade_intertwines hx hb ht' (fun p => (columnSpace_mul _ _ _).symm.trans (hf p).symm)
  have hh := ht.2 _ ha
  rwa [← hg, mul_assoc, T.mul_nonsing_inv (isUnit_iff_ne_zero.mpr ht.1), mul_one] at hh

end
end ZilberPink.Coordinates

/-!
## The generic Mumford–Tate group on a polynomial arc

The marking stays fixed at the center. A single arc tests containment
in every rational algebraic subgroup. Its exponents are chosen from
the line bound for the endomorphism variation.
-/

namespace ZilberPink.Coordinates.FlagJets

open AffinePrincipal Set Filter
open scoped Topology
noncomputable section

/-- Detection of parabolics for the endomorphism system suffices
to detect every rational group in the original marking. -/
theorem genericGroup_iff_curve {B : ModelObj} {r : ℕ} (V : Variation B.M r) (x : B.X)
    {g : ℂ → B.X} (hz : g 0 = x)
    (hnear : ∀ {Q : B.X → Prop}, B.M.Near x Q → ∀ᶠ t in 𝓝 0, Q (g t))
    (htest : ∀ A : Mat (r * r),
      (∀ᶠ t in 𝓝 0, A ∈ parabolicSpace V.endomorphisms.label (V.endomorphisms.H x (g t))) →
        B.M.Near x (fun y => A ∈ parabolicSpace V.endomorphisms.label (V.endomorphisms.H x y)))
    {G : Set (Mat r)} (hG : RationalGroup G) :
    V.genericGroup x ⊆ G ↔ ∀ᶠ t in 𝓝 0, V.markedGroup x (g t) ⊆ G := by
  have hs := B.smooth
  have hi := V.covers x
  have hx := V.openPatch x x hi
  constructor
  · intro hh
    have hg := (V.exists_genericGroup_near hs hx).1
    exact (hnear hg).mono fun _ hy => (hy (mem_univ _)).2.trans hh
  intro he
  have h₀ : V.markedGroup x x ⊆ G := by simpa only [hz] using he.self_of_nhds
  have hb := V.polarized x x hi
  have hm := (torus_le_pointGroup V.weight V.label (V.H x x)).trans h₀
  let R := lieSpace hG
  have hg : grade V.weight V.label (V.H x x) ∈ R := (hG.grade_mem_iff hb.basis hb.basis hm).mpr h₀
  have hr := GradingLie.rational_lie hG
  have hc := GradingLie.closed_lie hG
  obtain ⟨P, _⟩ := GradingProjector.exists_projector_lie hb hr hc hg
  have hP := V.near_grade_iff_parabolic hs hi hr hc hg P
  have hq : B.M.Near x (fun y => V.markedGroup x y ⊆ G ↔
      P.val ∈ parabolicSpace V.endomorphisms.label (V.endomorphisms.H x y)) :=
    (hx.and hP).mono fun y hy =>
      (hG.grade_mem_iff (V.polarized x y hy.1).basis hb.basis hm).symm.trans hy.2
  have hu := hnear hq
  have hv := htest P.val
    ((he.and hu).mono fun _ hy => hy.2.mp hy.1)
  exact V.genericGroup_subset_of_germ hs
    ((hx.and (hq.and hv)).mono fun _ hy _ => ⟨hy.1, hy.2.1.mpr hy.2.2⟩)

variable {d r N : ℕ} {p : PrimeChart.Pol d} {hp : p ≠ 0}
    (V : Variation (obj p hp).M r) (x : (obj p hp).X)

theorem genericGroup_test (h : Determines V.endomorphisms.label p.totalDegree N)
    {G : Set (Mat r)} (hG : RationalGroup G) :
    V.genericGroup x ⊆ G ↔ ∀ᶠ t in 𝓝 0, V.markedGroup x (shift x (arc d N t)) ⊆ G := by
  exact genericGroup_iff_curve (B := obj p hp) V x (g := fun t => shift x (arc d N t))
    (by simp only [arc_zero, shift_zero]) (fun he => (arc_tendsto d N).eventually ((near_iff_shift x _).mp he))
    (fun A => (h.preserves_iff_arc (V := V.endomorphisms) (x := x) A).mpr) hG

/-- Equality in the given marking, with no choice of conjugating
matrix. The center need not be Hodge generic. -/
theorem genericGroup_arc (h : Determines V.endomorphisms.label p.totalDegree N) :
    (V.pullback (regular_arcMap x N)).genericGroup (AffineLine.of 0 (zero_notMem_punctures x N)) =
      V.genericGroup x := by
  let P := punctures x N
  let z := AffineLine.of 0 (zero_notMem_punctures x N)
  let W := V.pullback (regular_arcMap x N)
  have he : arcMap x N z = x := arcMap_zero x N _
  apply Subset.antisymm
  · have hu := V.pullback_genericGroup_le (B := obj p hp) (A := LineProduct.base P)
      (regular_arcMap x N) z
    rwa [he] at hu
  apply (genericGroup_test V x h (W.rational_genericGroup (AffineLine.smooth P) z)).mpr
  have hm := (W.exists_genericGroup_near (AffineLine.smooth P) (W.openPatch z z (W.covers z))).1
  have hz : PlaneVariation.line P 0 = z := AffineLine.coord_injective
    ((PlaneVariation.coord_line (zero_notMem_punctures x N)).trans (AffineLine.coord_of ..).symm)
  have hnear : (AffineLine.model P).Near (PlaneVariation.line P 0)
      (fun t => W.markedGroup z t ⊆ W.genericGroup z) := by
    rw [hz]
    unfold Variation.GroupGerm at hm
    exact hm.mono fun t ht => (ht (mem_univ t)).2
  filter_upwards [(PlaneVariation.line_curve P).near (zero_notMem_punctures x N) hnear,
    P.finite_toSet.isClosed.isOpen_compl.eventually_mem (zero_notMem_punctures x N)] with t hG ht
  change V.markedGroup (arcMap x N z) (arcMap x N (PlaneVariation.line P t)) ⊆ _ at hG
  rwa [he, arcMap, PlaneVariation.coord_line ht] at hG

theorem domain_arc (h : Determines V.endomorphisms.label p.totalDegree N) :
    (V.pullback (regular_arcMap x N)).data.a (whole (AffineLine.Space (punctures x N))) =
      V.data.a (whole (obj p hp).X) := by
  let z := AffineLine.of 0 (zero_notMem_punctures x N)
  let W := V.pullback (regular_arcMap x N)
  have hg : W.genericGroup z = V.genericGroup x := genericGroup_arc V x h
  have he : W.H z z = V.H x x := by
    change V.H (arcMap x N z) (arcMap x N z) = V.H x x
    rw [show arcMap x N z = x from arcMap_zero x N _]
  change W.data.a (whole (LineProduct.base (punctures x N)).X) = _
  rw [W.domain_eq_generic_rank (B := LineProduct.base (punctures x N)) z, V.domain_eq_generic_rank (B := obj p hp) x, he]
  have hr : lieSpace (W.rational_genericGroup (AffineLine.smooth _) z) =
      lieSpace (V.rational_genericGroup (obj p hp).smooth x) := SetLike.coe_injective (congrArg lie hg)
  rw [hr]
  rfl

end
end ZilberPink.Coordinates.FlagJets

/-!
## A single curve for bounded-rank variations

Choose the integer N from a rank cutoff and a polynomial degree
cutoff. The same translated arc through any point preserves the
marked generic Hodge group and the algebraic monodromy Lie algebra
of every variation within the bounds. No statement about surjectivity
on fundamental groups or equality of integral monodromy is needed.
-/

namespace ZilberPink.Coordinates.FlagJets

open Set AffinePrincipal
noncomputable section

/-- The ordering of the Hodge labels and the weight are unrestricted.
The exponents depend on N and the base dimension. -/
theorem uniform_arc (R b : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ (d : ℕ) (p : PrimeChart.Pol d) (hp : p ≠ 0), p.totalDegree ≤ b →
      ∀ (x : (obj p hp).X) (r : ℕ), r ≤ R → ∀ V : Variation (obj p hp).M r,
        let z := AffineLine.of 0 (zero_notMem_punctures x N)
        let W := V.pullback (regular_arcMap x N)
        W.genericGroup z = V.genericGroup x ∧
        W.data.a (whole (AffineLine.Space (punctures x N))) = V.data.a (whole (obj p hp).X) ∧
        lieSpace (W.rational_algebraicMonodromy z) = lieSpace (V.rational_algebraicMonodromy x) := by
  obtain ⟨N, hN, hn⟩ := uniform_order ((R + R) * (R + R)) b
  refine ⟨N, hN, ?_⟩
  intro d p hp hb x r hr V z W
  have hu (s : ℕ) (hs : s ≤ R + R) (U : Variation (obj p hp).M s) :
      Determines U.endomorphisms.label p.totalDegree N :=
    hn (s * s) (Nat.mul_le_mul hs hs) _ _ hb
  have h := hu r (by omega) V
  refine ⟨genericGroup_arc V x h, domain_arc V x h, ?_⟩
  have he : arcMap x N z = x := arcMap_zero x N _
  have ht := V.monodromy_eq_of_frozenPair (A := LineProduct.base (punctures x N))
    (B := obj p hp) (regular_arcMap x N) z
  rw [he] at ht
  exact ht (genericGroup_arc (V.frozenPair x) x (hu (r + r) (Nat.add_le_add hr hr) _))

end
end ZilberPink.Coordinates.FlagJets
