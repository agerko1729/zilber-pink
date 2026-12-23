import ZilberPink.TernaryHeight.Blocks
import ZilberPink.PeriodModelComparison
import ZilberPink.RationalCurves.SmallDomains

/-!
# Finiteness with an elliptic comparison in moving orbit dimension at most two
-/

/-!
## Two moving orbit dimensions with arbitrary stationary factors

Compress the elliptic comparison separately at each point. For the
frozen fiber, choose its comparison once and hold the selected
Legendre parameters constant. Only the other two slots can vary.
On curves use finiteness for two moving invariants. In dimension at
least two no point can lose more orbit dimensions than the dimension
of the input. The relative point criterion gives optimal finiteness.
-/

namespace ZilberPink.Coordinates.MovingTwo

open Set ModelObj WeightedVariation Legendre.Factors
noncomputable section

variable {A B : ModelObj} {w : ℤ}

/-- Allow the frozen comparison to have a different number of slots. -/
def frozenPlus (F : WeightedVariation B.M w) (b : B.X) (U : WeightedVariation A.M w) :
    WeightedVariation A.M w :=
  (pullback (A.M.regular_const B.M b) F).plus U

theorem finite_of_curves (F : WeightedVariation B.M w) (b : B.X) (U : WeightedVariation A.M w)
    (hu : U.V.data.a (whole A.X) ≤ 2)
    (hc : ∀ Y : Subvariety A.X, sdim Y ≤ 1 →
      (optima (frozenPlus F b U).V.data.e (inside (Y : Set A.X))).Finite) :
    (frozenPlus F b U).V.FiniteOptima := by
  let C := pullback (A.M.regular_const B.M b) F
  let T := C.plus U
  apply T.V.finiteOptima_iff_finite_relativePoints.mpr
  intro Y _
  by_cases hd : sdim Y ≤ 1
  · have hi : Function.Injective (point : A.X → Subvariety A.X) := by
      intro x y he
      have hx : x ∈ (point y : Set A.X) := he ▸ (show x ∈ (point x : Set A.X) from rfl)
      exact hx
    exact ((hc Y hd).preimage hi.injOn).subset fun x hx => T.V.maximalDropsIn_optimal hx
  obtain ⟨y, _, he⟩ := (C.V.domain_isGreatest Y).1
  have htop : T.V.data.a Y ≤ C.V.data.a Y + U.V.data.a Y :=
    C.V.directSum_domain_le U.V (C.weight.trans U.weight.symm) Y
  have hbound := (U.V.domain_mono (le_whole Y)).trans hu
  apply finite_empty.subset
  intro x hx
  have hlow : C.V.data.a (point x) ≤ T.V.data.a (point x) := (MovingField.left C U).orbit_le _
  rw [Variation.domain_point, Variation.domain_point] at hlow
  have hsame : C.V.pointOrbitRank x = C.V.data.a Y := he
  have hh := hx.2.1
  rw [Variation.source_defect_point, Variation.source_defect_sdim] at hh
  omega

open Legendre.DisjointCusp Legendre.TriangleCusp AffineLine

private def slots {i : ℕ} (b : (power i).X) (j : ℕ) :
    Fin i ⊕ Fin j → (power j).X → line.X :=
  Sum.elim (fun m _ => origin.slot line i m b) (origin.slot line j)

private def params {i : ℕ} (b : (power i).X) (j : ℕ) :
    Parameters (frozenPlus (origin.joint line standard i) b (origin.joint line standard j))
      (values (slots b j)) where
  avoids _ _ := coord_notMem _
  factors x := by
    have he : periods (values (slots b j) x) =
        Sum.elim (periods (values (origin.slot line i) b)) (periods (values (origin.slot line j) x)) := by
      funext m
      cases m <;> rfl
    rw [he]
    exact ((ordinary_decomposition i).factors b).plus ((ordinary_decomposition j).factors x)

/-- The fixed parameters are arbitrary complex points. -/
theorem legendre {i j : ℕ} (b : (power i).X) (hj : (j : ℤ) ≤ 2) :
    (frozenPlus (origin.joint line standard i) b (origin.joint line standard j)).V.FiniteOptima := by
  classical
  apply finite_of_curves _ _ _ (by rwa [standard_power_domain])
  intro Y hd
  let J : Finset (Fin i ⊕ Fin j) := Finset.univ.image Sum.inr
  have hJ : J.card ≤ 2 := Finset.card_image_le.trans (by simp; omega)
  have hr : ∀ m, (power j).M.RegularInCharts line.M (slots b j m) := by
    rintro (m | m)
    · exact (power j).M.regular_const _ _
    exact origin.slot_regular line j m
  apply Legendre.ModularValuation.FixedSlots.two_moving (S := power j) (params b j) hr hd J hJ
  rintro (m | m) hm
  · exact ⟨Legendre.jInvariant (coord (origin.slot line i m b)), fun _ _ => rfl⟩
  exact (hm (Finset.mem_image.mpr ⟨m, Finset.mem_univ m, rfl⟩)).elim

theorem legendre_adjoint {i j : ℕ} (b : (power i).X) (hj : (j : ℤ) ≤ 2) :
    (frozenPlus (origin.joint line endStandard i) b (origin.joint line endStandard j)).V.FiniteOptima := by
  have h := (ShortPower.represents_endPower origin (B := line) standard i).pullback
    ((power j).M.regular_const (power i).M b)
  have hr : (frozenPlus (origin.joint line standard i) b (origin.joint line standard j)).V.LocalHodgeRepresentation
      (frozenPlus (origin.joint line endStandard i) b (origin.joint line endStandard j)).V :=
    representation_plus h (ShortPower.represents_endPower origin (B := line) standard j)
  exact hr.finiteOptima (power j).smooth (legendre b hj)

variable {V : WeightedVariation A.M w} {W : WeightedVariation B.M w}

/-- Freeze the chosen comparison of the sampled fiber. Compression
of the comparison of the other fiber can still depend on the point. -/
theorem finite_frozen (hm : ShortPower.Matches V W) (ha : V.V.data.a (whole A.X) ≤ 2)
    (hf : ∀ i j : ℕ, ∀ b : (origin.power B i).X, (j : ℤ) ≤ 2 →
      (frozenPlus (origin.joint B W i) b (origin.joint B W j)).V.FiniteOptima) (z : A.X) :
    (V.V.frozenPair z).FiniteOptima := by
  obtain ⟨i, b, hb⟩ := hm z
  let I := {j : ℕ // (j : ℤ) ≤ 2}
  let D := fun j : I => origin.power B j.val
  let U := fun j : I => frozenPlus (origin.joint B W i) b (origin.joint B W j.val)
  apply (FrozenOne.pair V z).finiteOptima_of_countable_matches D U (fun j => hf i j.val b j.property)
  intro x
  obtain ⟨j, hj, y, hy⟩ := ShortPower.Matches.short V W hm x
  have he : V.V.pointOrbitRank x ≤ V.V.data.a (whole A.X) :=
    (V.V.domain_isGreatest (whole A.X)).2 ⟨x, mem_univ _, rfl⟩
  have h : (V.freeze z).OrbitMatch (origin.joint B W i) x b := hb
  exact ⟨⟨j, hj.trans (he.trans ha)⟩, y, h.plus hy⟩

/-- The moving comparisons are pointwise. No regular choice of
Legendre parameters and no bound on the stationary rank is needed. -/
theorem elliptic_with_fixed {U C : WeightedVariation A.M 1}
    (hm : PointDecomposable U) (ha : U.V.data.a (whole A.X) ≤ 2) (hc : C.V.data.p (whole A.X) = 0) :
    (U.plus C).V.FiniteOptima :=
  FrozenOne.finiteOptima U C hc (finite_frozen hm.matches_standard ha (fun _ _ b hj => legendre b hj))

variable {r : ℕ} {S : Variation A.M r} {z : A.X} {D : S.MonodromySplit A.smooth z}

/-- Only the moving adjoint is compared with elliptic Hodge
structures. The period-zero part can have any orbit dimension. -/
theorem moving_match (hm : ShortPower.Matches (A := A) D.moving.weighted (B := line) endStandard)
    (ha : D.moving.variation.data.a (whole A.X) ≤ 2) : S.FiniteOptima := by
  have hf : ∀ x, (D.moving.variation.frozenPair x).FiniteOptima :=
    finite_frozen (V := D.moving.weighted) (W := endStandard) hm ha (fun _ _ b hj => legendre_adjoint b hj)
  exact FrozenOne.moving_finiteOptima (B := A) S.asWeighted D hf

theorem moving_fibers (hm : ∀ x, EllipticFiber (A := A) D.moving.weighted x)
    (ha : D.moving.variation.data.a (whole A.X) ≤ 2) : S.FiniteOptima :=
  moving_match (matches_endStandard hm) ha

/-- The bound can be checked in any marking independently of the
splitting used for the comparison. -/
theorem of_monodromy_rank (hm : ShortPower.MovingMatch (A := A) (B := line) S endStandard)
    (ha : S.monodromyOrbitRank z ≤ 2) : S.FiniteOptima := by
  obtain ⟨_, H, h⟩ := hm
  rw [H.orbitRank_at z] at ha
  exact moving_match h ha

theorem elliptic_moving_match {U : WeightedVariation A.M 1} (h : PointDecomposable (A := A) U) :
    ShortPower.MovingMatch (A := A) (B := line) U.V endStandard := by
  let v := Classical.arbitrary A.X
  obtain ⟨H⟩ := U.V.exists_monodromySplit_smooth A.smooth v
  refine ⟨v, H, fun x => ?_⟩
  obtain ⟨φ, hφ⟩ := (U.V.endSubsystem_representation A.smooth v H.moving).preferred x
  obtain ⟨k, y, hy⟩ := h.matches_standard x
  obtain ⟨j, _, hj⟩ := ShortPower.represented_match origin (B := line) standard k H.moving.weighted hy hφ.self
  exact ⟨j, hj⟩

/-- The number of slots and the number of constant Hecke classes
are both unrestricted. Only the joint monodromy orbit rank is bounded. -/
theorem elliptic {U : WeightedVariation A.M 1} (h : PointDecomposable (A := A) U)
    (ha : U.V.monodromyOrbitRank z ≤ 2) : U.V.PullbackZilberPink (A := A) :=
  U.V.pullbackZilberPink_iff.mpr (of_monodromy_rank (elliptic_moving_match h) ha)

end
end ZilberPink.Coordinates.MovingTwo

namespace ZilberPink.Fuchsian.SpinSquare.Dimension

open Coordinates
variable {A : ModelObj} {r : ℕ} {V : Variation A.M r} {z : A.X} {D : V.MonodromySplit A.smooth z}

/-- The ideals may be permuted by monodromy. There is no bound
on the generic Mumford–Tate orbit dimension of the original system. -/
theorem TernaryIdeals.finite_le_six (h : TernaryIdeals D) (hi : NullIdeals D) (hn : D.s ≤ 6) :
    V.FiniteOptima := by
  apply MovingTwo.moving_fibers (fun x => (h.splitFiber hi x).elliptic)
  have hd := h.domain_eq
  omega

theorem TernaryIdeals.pullback_le_six (h : TernaryIdeals D) (hi : NullIdeals D) (hn : D.s ≤ 6) :
    V.PullbackZilberPink (A := A) :=
  V.pullbackZilberPink_iff.mpr (h.finite_le_six hi hn)

open Matrix Set Legendre.Factors WeightedVariation
noncomputable section

/-- The rational null vector only has to be found in one marking. -/
theorem isotropic_at {U : Variation A.M 3} (h : Isotropic (U.Q z)) (x : A.X) : Isotropic (U.Q x) := by
  letI := A.M.pathConnected_points
  obtain ⟨γ⟩ := PathConnectedSpace.joined (A.M.point z) (A.M.point x)
  let g := U.transportChange γ
  let B := g.rationalLeft
  let f := (algebraMap ℚ ℂ).mapMatrix (m := Fin 3)
  have hb : f B = g.l := g.map_rationalLeft
  have ht : B.transpose * U.Q x * B = U.Q z := by
    apply (show Function.Injective f from Matrix.map_injective (algebraMap ℚ ℂ).injective)
    rw [map_mul, map_mul, hb, show f B.transpose = (f B).transpose from rfl, hb]
    exact (pairing_isometry_iff (U.Q x) (U.Q z) g.l).mp (U.transportChange_isometry γ)
  obtain ⟨v, hv, he⟩ := h
  have hi : Function.Injective B.mulVec := mulVec_injective_of_isUnit
    ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr g.det_rationalLeft_ne_zero))
  refine ⟨B.mulVec v, fun e => hv (hi (e.trans (mulVec_zero _).symm)), ?_⟩
  rw [qpair, dotProduct_mulVec, vecMul_mulVec, ←dotProduct_mulVec, mulVec_mulVec, ht]
  exact he

/-- No invariant split integral lattice is required for this comparison. -/
theorem elliptic_of_isotropic (U : Variation A.M 3) (hw : U.weight = 0)
    (hp : 0 < U.data.p (whole A.X)) (hi : Isotropic (U.Q z)) (x : A.X) :
    EllipticFiber (A := A) ⟨3, U, hw⟩ x := by
  have h := U.polarized x x (U.covers x)
  rw [hw] at h
  let F : Frame := ⟨U.label, U.Q x, U.H x x, h, shape_of_adjacent h (U.adjacent_of_positive_period hp)⟩
  obtain ⟨L⟩ := F.ellipticLift (isotropic_at hi x)
  obtain ⟨φ, hφ⟩ := L.representation.preferred Joint.mark
  refine ⟨base, L.elliptic, Joint.mark, 1, fun _ => L.τ, ⟨Decomposition.single L.pos⟩,
    φ, L.elliptic.V.covers _, U.covers x, hφ.self.2.2.1, ?_⟩
  intro t ht
  change φ _ = torusOperator U.weight U.label (U.H x x) t
  rw [hw]
  exact hφ.self.2.2.2 t ht

private theorem match_three {U : WeightedVariation A.M 0} (hr : U.r = 3)
    (hp : 0 < U.V.data.p (whole A.X)) (hu : U.V.UnipotentGenerators z) :
    ShortPower.Matches (A := A) U (B := line) endStandard := by
  obtain ⟨s, W, hw⟩ := U
  change s = 3 at hr
  subst s
  exact matches_endStandard (elliptic_of_isotropic W hw hp (TernaryHeight.isotropic_of_generators (A := A) hp hu))

/-- The sum can have arbitrarily many moving summands. Unipotent
generation is required separately only for summands that move. -/
theorem small_domains {w : ℤ} (L : List (WeightedVariation A.M w))
    (h : ∀ U ∈ L, 0 < U.V.data.p (whole A.X) → U.V.monodromyOrbitRank z ≤ 1 ∧ U.V.UnipotentGenerators z)
    (ha : (sum L).V.monodromyOrbitRank z ≤ 2) :
    (sum L).V.PullbackZilberPink (A := A) := by
  apply (sum L).V.pullbackZilberPink_iff.mpr
  apply MovingTwo.of_monodromy_rank (z := z) _ ha
  apply ShortPower.MovingMatch.sum L
  intro U hU
  by_cases hp : 0 < U.V.data.p (whole A.X)
  · obtain ⟨hd, hg⟩ := h U hU hp
    obtain ⟨D⟩ := U.V.exists_monodromySplit_smooth A.smooth z
    have hu := hg.moving D
    have hr := D.rank_three_of_monodromy_one hp hd hu
    have ht : 0 < D.moving.variation.data.p (whole A.X) := by rwa [D.moving_period]
    exact ⟨z, D, match_three (U := D.moving.weighted) hr ht hu⟩
  exact .of_fixed (le_antisymm (le_of_not_gt hp) (Int.natCast_nonneg _))

end
end ZilberPink.Fuchsian.SpinSquare.Dimension

namespace ZilberPink.Coordinates.BKU

open Set Fuchsian.SpinSquare.Dimension

/-- Both atypicality tests at a proper arithmetic level on any smooth base. -/
theorem ternary_moving_two {A : ModelObj} {r : ℕ} (V : Variation A.M r) (z : A.X)
    (Γ : Subgroup (RationalChange r)) (hg : V.monodromyGroup z ≤ Γ)
    (hl : V.ArithmeticLevel A.smooth z Γ) (hp : IsProperMap (V.hodgePeriodMap hg A.smooth))
    (D : V.MonodromySplit A.smooth z) (h : TernaryIdeals (A := A) D)
    (hi : NullIdeals D) (hn : D.s ≤ 6) :
    (maximalMembers (atypical V hg)).Finite ∧ ZilberPink.locus (atypical V hg) ≠ univ :=
  of_pullbackZilberPink (h.pullback_le_six hi hn) z Γ hg hl hp

end ZilberPink.Coordinates.BKU
