import ZilberPink.OrbitLoss.Filtration
import ZilberPink.PointBounds.Pairs
import ZilberPink.BKUCoupledCoordinates

/-!
# Independence of systems of different adjoint Hodge types

At a point of full individual orbit rank, the independent part
of the first Lie algebra is a rational ideal. A zero ideal would
transfer every adjoint level bound from the second algebra to the first.
-/

namespace ZilberPink.Coordinates.OrbitLoss

open Classical GradeProjection HodgeSum PairGain PairLoss WeightedVariation
noncomputable section

variable {B : ModelObj} {w : ℤ} {z x : B.X}
local notation "W" => WeightedVariation B.M w
local notation "Y" => whole B.X

/-- With zero left axis, every grading eigenvalue on the first
algebra must occur on the second. For an excluded index, the
shifted grading on the joint point algebra is invertible. -/
private theorem transfer (U V : W) {k : ℤ}
    (hu : U.V.pointLieSpace x = lieSpace (U.V.rational_genericGroup B.smooth x))
    (hv : LevelAtMost (B := B) V.V k) (he : axisLeft U V x = ⊥) :
    LevelAtMost (B := B) U.V k := by
  let J : Variation B.M (U.r + V.r) := (U.plus V).V
  let H := J.pointLieSpace x
  let F := J.H x x
  let a := J.label
  have hf := (J.polarized x x (J.covers x)).basis
  let D := bracket (grade J.weight a F)
  have hd : ∀ X ∈ H, D X ∈ H := fun _ h =>
    (J.markedGroup_rational (J.covers x)).commutator_mem_lie (J.grade_mem_markedLie (J.covers x)) h
  let B₁ := U.V.H x x
  let B₂ := V.V.H x x
  have hb := (V.V.polarized x x (V.V.covers x)).basis
  have eq (X : Mat U.r) (Z : Mat V.r) :
      sandwich F⁻¹ F (block X Z) = block (B₁⁻¹ * X * B₁) (B₂⁻¹ * Z * B₂) := by
    change (block B₁ B₂)⁻¹ * block X Z * block B₁ B₂ = _
    rw [block_inv (U.V.polarized x x (U.V.covers x)).basis hb, block_mul, block_mul]
  apply (level_iff_filtration U.V x k).mpr
  intro X hX i j hij
  let t := U.V.label i - U.V.label j
  let c := ((2 * t : ℤ) : ℂ)
  let f := D.restrict hd - c • LinearMap.id
  have entry (R : H) (l m : Fin (U.r + V.r)) :
      sandwich F⁻¹ F (f R).val l m =
        (((2 * (a l - a m) : ℤ) : ℂ) - c) * sandwich F⁻¹ F R.val l m := by
    change sandwich F⁻¹ F (D R.val - c • R.val) l m = _
    rw [map_sub, Matrix.sub_apply, map_smul, Matrix.smul_apply, smul_eq_mul, sub_mul]
    exact congrArg (· - _) (bracket_coord J.weight a hf R.val l m)
  have inj : Function.Injective f := by
    apply LinearMap.ker_eq_bot.mp
    refine bot_unique fun R hR => Subtype.ext ?_
    let A := (projLeft U.r V.r).l R.val
    let Z := (projRight U.r V.r).l R.val
    have h₁ : R.val = block A Z := U.V.directSum_lie_block V.V (U.weight.trans V.weight.symm) x R.property
    obtain ⟨_, _, hr, _⟩ := (right_chart U V x).projection (U.weight.trans V.weight.symm)
    change H.map _ = V.V.pointLieSpace x at hr
    have hm : Z ∈ V.V.pointLieSpace x := hr ▸ Submodule.mem_map_of_mem R.property
    let G := V.V.rational_genericGroup B.smooth x
    have hz := lieSpace_mono (V.V.markedGroup_rational (V.V.covers x)) G
      (pointGroup_le _ _ _ G (V.V.torus_subset_genericGroup x)) hm
    have hZ : Z = 0 := by
      apply sandwich_inj (isUnit_iff_ne_zero.mpr hb)
      ext l m
      rw [map_zero, Matrix.zero_apply]
      have h := entry R (Fin.natAdd U.r l) (Fin.natAdd U.r m)
      rw [show f R = 0 from hR, Submodule.coe_zero, map_zero, Matrix.zero_apply, h₁, eq, block_rr] at h
      rcases mul_eq_zero.mp h.symm with h | h
      · change _ - ((2 * t : ℤ) : ℂ) = 0 at h
        have e := Int.cast_inj.mp (sub_eq_zero.mp h)
        rw [show a = Fin.append U.V.label V.V.label from rfl, Fin.append_right, Fin.append_right] at e
        exact hv x Z hz l m (lt_abs.mpr (Or.inr (by omega)))
      exact h
    have hA := (mem_left U V x A).mpr (hZ ▸ h₁ ▸ R.property)
    rw [he] at hA
    change R.val = 0
    rw [h₁, hZ, show A = 0 from hA]
    ext l m
    induction l using Fin.addCases <;> induction m using Fin.addCases <;> simp
  obtain ⟨Z, hZ⟩ := lift_left U V x (hu.symm ▸ hX)
  obtain ⟨R, hR⟩ := LinearMap.surjective_of_injective inj ⟨block X Z, hZ⟩
  have h := entry R (Fin.castAdd V.r i) (Fin.castAdd V.r j)
  rw [hR, eq, block_ll, show a = Fin.append U.V.label V.V.label from rfl, Fin.append_left, Fin.append_left] at h
  simpa only [t, c, sub_self, zero_mul] using h

/-- An ordinary rationally simple factor adds no loss to a system
of strictly lower adjoint level, even if that system loses rank. -/
theorem mixed_pair_of_level (U V : W) {k : ℤ} (hf : U.V.FullMonodromyLie B.smooth z)
    (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)))
    (hu : ¬LevelAtMost (B := B) U.V k) (hv : LevelAtMost (B := B) V.V k)
    (hx : U.V.pointOrbitRank x = U.V.data.a Y) :
    score (point x) Y {U, V} = score (point x) Y {V} := by
  have hat : U.V.pointLieSpace x = lieSpace (U.V.rational_genericGroup B.smooth x) :=
    (hf.pointLieSpace_of_max hx).trans (hf.at_point x)
  have he := (simple_axisLeft U V hf hs hx).resolve_left fun h => hu (transfer U V hat hv h)
  have hr : (U.plus V).V.pointOrbitRank x - V.V.pointOrbitRank x = U.V.data.a Y := by
    rw [rank_axisLeft, he]
    exact hx
  have hl : (U.plus V).V.data.a Y ≤ U.V.data.a Y + V.V.data.a Y :=
    U.V.directSum_domain_le V.V (U.weight.trans V.weight.symm) _
  have h := le_whole (point x)
  refine le_antisymm ?_ (score_mono h (Finset.subset_insert _ _))
  rw [score_pair h, score_singleton h, loss, loss, Variation.domain_point, Variation.domain_point]
  omega

end
end ZilberPink.Coordinates.OrbitLoss

/-!
## A transverse pair loss forces adjoint level at most one

If neither summand loses orbit dimension, a pair loss removes the
independent copy of the first simple Lie algebra. This copy is
stable under the grading and disjoint from the point Lie algebra.
-/

namespace ZilberPink.Coordinates.OrbitLoss

open Set GradeProjection HodgeSum PairGain PairLoss WeightedVariation
noncomputable section

variable {B : ModelObj} {w : ℤ} {z x : B.X} (U V : WeightedVariation B.M w)
    (hf : U.V.FullMonodromyLie B.smooth z)
    (hs : NoProperRationalIdeal (lieSpace (U.V.rational_algebraicMonodromy z)))
local notation "Y" => whole B.X

include hf hs in
/-- A positive generic contribution of U over V puts the whole
first axis in the generic Lie algebra, in every marking. -/
theorem generic_axis (hh : V.V.data.a Y < (U.plus V).V.data.a Y)
    {T : Mat U.r} (ht : T ∈ lieSpace (U.V.rational_genericGroup B.smooth x)) :
    block T 0 ∈ lieSpace ((U.plus V).V.rational_genericGroup B.smooth x) := by
  let J : Variation B.M (U.r + V.r) := (U.plus V).V
  obtain ⟨y, hy, hj⟩ := ((U.plus V).V.domain_isGreatest Y).1
  have hu := (MovingField.left U V).max_of_max B.smooth hy hj
  have hv := (MovingField.right U V).max_of_max B.smooth hy hj
  have ha : axisLeft U V y = U.V.pointLieSpace y := by
    refine (simple_axisLeft U V hf hs hu).resolve_left fun e => ?_
    have hl := rank_axisLeft U V y
    rw [e, Filtered.rank, bot_inf_eq, sub_self, hv, hj] at hl
    exact hh.ne' (sub_eq_zero.mp hl)
  letI := B.M.pathConnected_points
  let γ := PathConnectedSpace.somePath (B.M.point x) (B.M.point y)
  let e := U.V.transportChange γ
  have hu' : e.act T ∈ axisLeft U V y := by
    rw [ha, hf.pointLieSpace_of_max hu, hf.at_point y]
    exact e.maps_lie (U.V.transport_maps_genericGroup γ) ht
  have hm : block (e.act T) (0 : Mat V.r) ∈ lie (J.genericGroup y) := by
    rw [J.genericGroup_eq_of_max B.smooth (J.group_of_max_orbit_smooth B.smooth hy hj)]
    exact (mem_left U V y _).mp hu'
  have he : (J.transportChange γ.symm).act (block (e.act T) (0 : Mat V.r)) = block T 0 := by
    change (J.transportChange γ.symm).l * _ * (J.transportChange γ.symm).v = _
    rw [J.transportChange_symm γ]
    change (J.transportChange γ).v * _ * (J.transportChange γ).l = _
    rw [← J.transportChange_symm_l]
    let hw := U.weight.trans V.weight.symm
    change ((U.V.directSum V.V hw).transportChange γ.symm).l * _ *
      ((U.V.directSum V.V hw).transportChange γ).l = _
    rw [U.V.directSum_transport, U.V.directSum_transport,
      block_mul, block_mul, mul_zero, zero_mul, U.V.transportChange_symm_l]
    exact congrArg (fun S => block S (0 : Mat V.r)) (e.reverse_act T)
  rw [← he]
  exact (J.transportChange γ.symm).maps_lie (J.transport_maps_genericGroup γ.symm) hm

include hf hs in
/-- Only U needs full individual rank if the pair loses strictly
more orbit dimension than V. -/
theorem level_of_relative_pair_drop
    (hu : U.V.pointOrbitRank x = U.V.data.a Y)
    (hd : (U.plus V).V.pointOrbitRank x - V.V.pointOrbitRank x < (U.plus V).V.data.a Y - V.V.data.a Y)
    (ht : lieSpace ((U.plus V).V.rational_genericGroup B.smooth x) ≤
      (U.plus V).V.pointLieSpace x ⊔ horizontalSpace (U.plus V).V.label ((U.plus V).V.H x x)) :
    LevelAtMostOne (B := B) U.V := by
  have hi := rank_axisLeft U V x
  have he : axisLeft U V x = ⊥ := by
    refine (simple_axisLeft U V hf hs hu).resolve_right fun e => ?_
    rw [e] at hi
    change (U.plus V).V.pointOrbitRank x - V.V.pointOrbitRank x = U.V.pointOrbitRank x at hi
    have hl : (U.plus V).V.data.a Y ≤ U.V.data.a Y + V.V.data.a Y :=
      U.V.directSum_domain_le V.V (U.weight.trans V.weight.symm) _
    omega
  rw [he, Filtered.rank, bot_inf_eq, sub_self] at hi
  have hj : V.V.data.a Y < (U.plus V).V.data.a Y := by omega
  let J : Variation B.M (U.r + V.r) := (U.plus V).V
  let H := J.pointLieSpace x
  let C := (U.V.pointLieSpace x).map (CoupledLie.leftBlock U.r V.r)
  have hh : Disjoint H C := by
    apply Submodule.disjoint_def.mpr
    rintro _ hm ⟨T, _, rfl⟩
    have hz := (mem_left U V x T).mpr hm
    rw [he] at hz
    rw [show T = 0 from hz, map_zero]
  have hU := (hf.pointLieSpace_of_max hu).trans (hf.at_point x)
  have hC : C ≤ lieSpace (J.rational_genericGroup B.smooth x) := by
    rintro _ ⟨T, hm, rfl⟩
    exact generic_axis U V hf hs hj (hU ▸ hm)
  let g := grade J.weight J.label (J.H x x)
  have hg : g ∈ H := J.grade_mem_markedLie (J.covers x)
  have ha : ∀ X ∈ H, bracket g X ∈ H := fun _ hX =>
    (J.markedGroup_rational (J.covers x)).commutator_mem_lie hg hX
  have hc : ∀ X ∈ C, bracket g X ∈ C := by
    rintro _ ⟨T, hT, rfl⟩
    let A := (projLeft U.r V.r).l g
    let D := (projRight U.r V.r).l g
    have ek : g = block A D := U.V.directSum_lie_block V.V (U.weight.trans V.weight.symm) x hg
    have hk := project_first U V x (ek ▸ hg)
    refine ⟨A * T - T * A, (U.V.markedGroup_rational (U.V.covers x)).commutator_mem_lie hk hT, ?_⟩
    change block (A * T - T * A) (0 : Mat V.r) =
      g * block T (0 : Mat V.r) - block T (0 : Mat V.r) * g
    rw [ek, block_mul, block_mul, block_sub, zero_mul, mul_zero, sub_zero]
  have hb := horizontal_of_disjoint (J.polarized x x (J.covers x)).basis hh ha hc (hC.trans ht)
  apply (level_one_iff_horizontal U.V x).mpr
  intro T hT i j hij
  have hTC : block T 0 ∈ C := ⟨T, hU.symm ▸ hT, rfl⟩
  have h₁ : Fin.append U.V.label V.V.label (Fin.castAdd V.r i) + 1 <
      Fin.append U.V.label V.V.label (Fin.castAdd V.r j) := by simpa using hij
  have h₂ := hb hTC _ _ h₁
  change ((block (U.V.H x x) (V.V.H x x))⁻¹ * block T (0 : Mat V.r) *
    block (U.V.H x x) (V.V.H x x)) (Fin.castAdd V.r i) (Fin.castAdd V.r j) = 0 at h₂
  rwa [block_inv (U.V.polarized x x (U.V.covers x)).basis (V.V.polarized x x (V.V.covers x)).basis,
    block_mul, block_mul, block_ll] at h₂

include hf hs in
/-- If the pair loses orbit dimension at an ordinary point of both
summands, horizontality modulo the point Lie algebra forces the
first summand to have adjoint Hodge level at most one. -/
theorem level_of_pair_drop
    (hu : U.V.pointOrbitRank x = U.V.data.a Y) (hv : V.V.pointOrbitRank x = V.V.data.a Y)
    (hd : (U.plus V).V.pointOrbitRank x < (U.plus V).V.data.a Y)
    (ht : lieSpace ((U.plus V).V.rational_genericGroup B.smooth x) ≤
      (U.plus V).V.pointLieSpace x ⊔ horizontalSpace (U.plus V).V.label ((U.plus V).V.H x x)) :
    LevelAtMostOne (B := B) U.V :=
  level_of_relative_pair_drop U V hf hs hu (by omega) ht

end
end ZilberPink.Coordinates.OrbitLoss
