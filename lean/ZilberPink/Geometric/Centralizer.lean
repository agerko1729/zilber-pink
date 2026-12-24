import ZilberPink.BKUAnchorCentralizerIdentity
import ZilberPink.Geometric.Factors
import ZilberPink.JointDominanceMinimal
import ZilberPink.BKUJointRestriction
import ZilberPink.Geometric.Families
import ZilberPink.ZFAxis
import ZilberPink.EARecover
import ZilberPink.ComparisonTraceLift
import ZilberPink.HodgeHeight.Grading
import ZilberPink.EARank
import ZilberPink.Geometric.Spread
import ZilberPink.RationalCurves.Neat

/-!
# Finiteness when the centralizer moves the Hodge flag in at most one direction

For any fixed closed input and neat monodromy, only finitely many
weak optima satisfy the centralizer test. Along a smooth open of
the member, the test concerns elements of the ambient monodromy
Lie algebra commuting with the restricted monodromy Lie algebra.
Their image modulo the flag stabilizer must have dimension at most one.
For arithmetic special subvarieties the test on the arithmetic
envelope also suffices for finiteness of source optima.
-/

namespace ZilberPink.Coordinates.Variation
open EndHodge Matrix Set
open scoped ComplexOrder

/-- Split any ambient monodromy tangent into one lying in the ideal and
one commuting with the ideal. Its orthogonal complement is invariant
even when closure of the ideal under the adjoint has not been given. -/
theorem ideal_split {B : ModelObj} {r : ℕ} (V : Variation B.M r) (z : B.X) {J : Submodule ℂ (Mat r)}
    (hle : J ≤ lieSpace (V.rational_algebraicMonodromy z))
    (hi : ∀ A ∈ lieSpace (V.rational_algebraicMonodromy z), ∀ T ∈ J, A*T - T*A ∈ J)
    {X : Mat r} (hX : X ∈ lieSpace (V.rational_algebraicMonodromy z)) :
    ∃ Y ∈ J, ∀ A ∈ J, Commute A (X-Y) := by
  let W := weilForm V.weight V.label (V.Q z) (V.H z z)
  have hw : W.PosDef := weil_posDef (V.polarized z z (V.covers z))
  obtain ⟨E, he⟩ := ComplexEmbedding.exists_space (subspace J)
  let K := E.perpendicular (action W)
  have hcomp : IsCompl (subspace J) K := by
    simpa only [he] using E.isCompl_perpendicular (action_posDef hw)
  have hx : pack X ∈ subspace J ⊔ K := by rw [hcomp.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨u, hu, v, hv, heq⟩ := Submodule.mem_sup.mp hx
  let Y := unpack u
  have hb : Y ∈ J := hu
  have he' : X - Y = unpack v := by
    have h : Y + unpack v = X := (congrArg unpack heq).trans (unpack_pack X)
    rw [← h, add_sub_cancel_left]
  refine ⟨Y, hb, fun A hA => ?_⟩
  have hk : MapsTo (ad A).mulVec K K := by
    obtain ⟨T, hT, heT⟩ := V.exists_lie_monodromy_adjoint (V.normalMonodromy_smooth B.smooth z) (hle hA)
    apply E.mapsTo_perpendicular (ad_adjoint ((Matrix.isUnit_iff_isUnit_det _).mp hw.isUnit) heT)
      (action_posDef hw).isHermitian
    rw [he]
    intro w hw'
    change (ad T).mulVec w ∈ subspace J
    rw [← pack_unpack w, ad_mulVec_pack, mem_subspace, unpack_pack]
    exact hi T hT _ hw'
  let D := A * (X - Y) - (X - Y) * A
  have hD : D ∈ J := by
    have ht : D = (Y * A - A * Y) - (X * A - A * X) := by
      unfold D
      rw [mul_sub, sub_mul]
      abel
    rw [ht]
    exact J.sub_mem (hi Y (hle hb) A hA) (hi X hX A hA)
  have h₁ : pack D ∈ subspace J := by rwa [mem_subspace, unpack_pack]
  have h₂ : pack D ∈ K := by
    unfold D
    rw [← ad_mulVec_pack, he', pack_unpack]
    exact hk hv
  have hzero := Submodule.disjoint_def.mp hcomp.disjoint _ h₁ h₂
  exact sub_eq_zero.mp ((unpackEquiv r).symm.injective (hzero.trans (map_zero _).symm))

end ZilberPink.Coordinates.Variation

/-!
## Contracted period images and commuting directions

Suppose a represented variation has constant period image on a
regular pullback. Its monodromy orbit dimension on the base is
bounded by the rank of the commuting directions modulo the flag
stabilizer at the member.
-/

namespace ZilberPink.Coordinates.Variation

open HodgeSum
noncomputable section
variable {A B : ModelObj} {r s : ℕ} {V : Variation B.M r} {U : Variation B.M s}
  (h : V.LocalHodgeRepresentation U) (hw : V.weight = U.weight)

local notation "J" => V.directSum U hw
local notation "L" => MTQuotient.l (projLeft r s)
local notation "R" => MTQuotient.l (projRight r s)

private theorem monodromy_blocks (z : B.X) :
    JointCentralizer.Blocks (lieSpace ((J).rational_algebraicMonodromy z)) :=
  fun _ ht => JointCentralizer.generic_blocks V U hw z _ ((J).lie_algebraicMonodromy_le B.smooth z ht)

include h in
private theorem joint_parabolic (z : B.X) {T : Mat (r+s)}
    (ht : T ∈ lieSpace ((J).rational_algebraicMonodromy z))
    (hL : L T ∈ parabolicSpace V.label (V.H z z)) :
    R T ∈ parabolicSpace U.label (U.H z z) := by
  let N := lieSpace ((J).rational_algebraicMonodromy z)
  let F := parabolicSpace (J).label ((J).H z z)
  let G := parabolicSpace V.label (V.H z z)
  have he (X : Mat (r+s)) (hx : X ∈ N) :
      X ∈ F ↔ L X ∈ G ∧ R X ∈ parabolicSpace U.label (U.H z z) := by
    conv_lhs => rw [monodromy_blocks hw z X hx]
    exact block_mem_parabolic _ _ _ _ _ _
  have hf : N ⊓ F ≤ G.comap L := fun _ hx => ((he _ hx.1).mp hx.2).1
  have hj : V.LocalHodgeRepresentation (J) := WeightedVariation.representation_pair
    (U := V.asWeighted) (W := ⟨s, U, hw.symm⟩) (.refl V) h
  have hr : Filtered.rank F N ≤ Filtered.rank G (N.map L) := by
    rw [(V.monodromy_projections U z hw).1]
    exact hj.monodromy_rank_le z
  have hk : N ⊓ G.comap L ≤ F := by
    have hd := Filtered.rank_sub_map_of_preserves hf
    have hh : Filtered.rank F (N ⊓ G.comap L) ≤ 0 := by omega
    unfold Filtered.rank at hh
    have hu : (N ⊓ G.comap L) ⊓ F = N ⊓ G.comap L :=
      Submodule.eq_of_le_of_finrank_le inf_le_left (by omega)
    exact hu.ge.trans inf_le_right
  exact ((he T ht).mp (hk ⟨ht, hL⟩)).2

private theorem projection_ideal (z : B.X) :
    let N := lieSpace ((J).rational_algebraicMonodromy z)
    ∀ X ∈ N, ∀ T ∈ N ⊓ (R).ker, X*T - T*X ∈ N ⊓ (R).ker := by
  rintro N X hx T ⟨ht, hr⟩
  refine ⟨((J).rational_algebraicMonodromy z).commutator_mem_lie hx ht, ?_⟩
  change R (X*T-T*X) = 0
  have hb := monodromy_blocks hw z
  rw [hb X hx, hb T ht, block_mul, block_mul, block_sub, (projRight r s).l_eq (project_right _ _),
    show R T = 0 from hr, mul_zero, zero_mul, sub_zero]

end
end ZilberPink.Coordinates.Variation

namespace ZilberPink.Coordinates.Variation
open HodgeSum
noncomputable section
variable {A B : ModelObj} {r s : ℕ} {V : Variation B.M r} {U : Variation B.M s}
local notation "L" => MTQuotient.l (projLeft r s)
local notation "R" => MTQuotient.l (projRight r s)

/-- Ambient orbit dimension of directions commuting with the monodromy
on a regular pullback. Both are computed in the marking of the point. -/
def commutingRank (V : Variation B.M r) {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f) (x : A.X) : ℤ :=
  Filtered.rank (parabolicSpace V.label (V.H (f x) (f x)))
    (lieSpace (V.rational_algebraicMonodromy (f x)) ⊓ (V.pullback hf).monodromyCentralizer x)

/-- If a represented variation contracts the image, its entire moving
orbit dimension is accounted for by commuting directions. -/
theorem LocalHodgeRepresentation.rank_of_contracted
    (h : V.LocalHodgeRepresentation U) (hw : V.weight = U.weight)
    {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)
    (hp : (U.pullback hf).data.p (whole A.X) = 0) (x : A.X) :
    U.monodromyOrbitRank (f x) ≤ V.commutingRank (A := A) (B := B) hf x := by
  let D := V.directSum U hw
  let z := f x
  let N := lieSpace (D.rational_algebraicMonodromy z)
  let P := lieSpace ((D.pullback hf).rational_algebraicMonodromy x)
  let I := N ⊓ (R).ker
  have h₀ : lieSpace ((U.pullback hf).rational_algebraicMonodromy x) = ⊥ :=
    Submodule.finrank_eq_zero.mp ((U.pullback hf).monodromyDimension_zero_of_period_zero x hp)
  obtain ⟨pl, pr⟩ := (V.pullback hf).monodromy_projections (U.pullback hf) x hw
  change P.map L = _ at pl
  change P.map R = _ at pr
  rw [h₀] at pr
  have hP : P ≤ I := fun T ht => ⟨D.lie_monodromy_pullback_le hf x ht,
    pr.le (Submodule.mem_map_of_mem ht)⟩
  obtain ⟨nl, nr⟩ := V.monodromy_projections U z hw
  let K := lieSpace (V.rational_algebraicMonodromy z) ⊓ (V.pullback hf).monodromyCentralizer x
  let T := N ⊓ K.comap L
  have hu : lieSpace (U.rational_algebraicMonodromy z) ≤ T.map R := by
    intro B' ht
    obtain ⟨X, hx, rfl⟩ := nr.ge ht
    obtain ⟨Y, hy, hs⟩ := D.ideal_split z (show I ≤ N from inf_le_left) (projection_ideal hw z) hx
    have hz : X-Y ∈ N := N.sub_mem hx hy.1
    have hl : L (X-Y) ∈ K := by
      refine ⟨nl.le (Submodule.mem_map_of_mem hz), fun E he => ?_⟩
      obtain ⟨F, hF, rfl⟩ := pl.ge he
      exact (JointCentralizer.commute_blocks (monodromy_blocks hw z _ hz)
        (monodromy_blocks hw z _ (hP hF).1) (hs _ (hP hF))).1
    exact ⟨X-Y, ⟨hz, hl⟩, by rw [map_sub, show R Y = 0 from hy.2, sub_zero]⟩
  let F := parabolicSpace V.label (V.H z z)
  let G := parabolicSpace U.label (U.H z z)
  have hh : T ⊓ F.comap L ≤ G.comap R := fun X hX => joint_parabolic h hw z hX.1.1 hX.2
  have hd := Filtered.rank_sub_map_of_preserves hh
  have hn := Filtered.rank_nonneg (F.comap L) (T ⊓ G.comap R)
  have he : Filtered.rank F (T.map L) = Filtered.rank (F.comap L) T :=
    Filtered.rank_map_of_iff _ _ _ _ (fun _ _ => Iff.rfl)
  have hv : T.map L ≤ K := Submodule.map_le_iff_le_comap.mpr inf_le_right
  change Filtered.rank G _ ≤ Filtered.rank F K
  exact (Filtered.rank_mono G hu).trans ((show Filtered.rank G (T.map R) ≤ Filtered.rank F (T.map L)
    by omega).trans (Filtered.rank_mono F hv))

end
end ZilberPink.Coordinates.Variation

/-! ## Full infinitesimal monodromy on an irreducible image -/

namespace ZilberPink.Coordinates.Variation
open Set
noncomputable section

variable {A B : ModelObj} {r : ℕ} (V : Variation B.M r)

private theorem full_iff_dimension (x : B.X) :
    V.FullMonodromyLie B.smooth x ↔ V.monodromyDimension x = V.data.g (whole B.X) := by
  obtain ⟨y, _, hy⟩ := (V.group_isGreatest (whole B.X)).1
  have he : lieSpace (V.rational_genericGroup B.smooth y) = V.pointLieSpace y := by
    ext T
    change T ∈ lie (V.genericGroup y) ↔ T ∈ lie (V.markedGroup y y)
    rw [V.genericGroup_eq_of_max B.smooth hy]
  rw [V.monodromyDimension_constant x y, ←hy]
  change _ ↔ Module.finrank ℂ (lieSpace (V.rational_algebraicMonodromy y)) = Module.finrank ℂ (V.pointLieSpace y)
  rw [←he]
  constructor
  · intro h
    rw [show lieSpace _ = lieSpace _ from h.at_point y]
  intro hh
  have hf : V.FullMonodromyLie B.smooth y :=
    Submodule.eq_of_le_of_finrank_eq (V.lie_algebraicMonodromy_le B.smooth y) hh
  exact hf.at_point x

/-- Equality of the Lie algebras of monodromy and the generic group
on a dense smooth piece. Both dimensions are unfiltered. -/
def RestrictedFull (W : Subvariety B.X) : Prop :=
  let P := AnchorSpread.piece B W
  (V.pullback P.regular).FullMonodromyLie P.B.smooth (Classical.arbitrary P.B.X)

variable {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)

theorem restrictedFull_iff {W : Subvariety B.X} (h : hf.imageClosure (whole A.X) = W) (x : A.X) :
    V.RestrictedFull W ↔ (V.pullback hf).FullMonodromyLie A.smooth x := by
  let P := AnchorSpread.piece B W
  have he : closure (range f) = (W : Set B.X) := by
    rw [←h]
    change closure (range f) = closure (f '' univ)
    rw [image_univ]
  change (V.pullback P.regular).FullMonodromyLie P.B.smooth _ ↔ _
  rw [full_iff_dimension (B := P.B), full_iff_dimension (B := A),
    (V.pullback_ranks P.regular B.smooth _).1, (V.pullback_ranks hf B.smooth _).1,
    P.image_of_whole, h, V.monodromyDimension_eq_of_piece hf he P x (Classical.arbitrary P.B.X)]

theorem pullback_restrictedFull (T : Subvariety A.X) :
    (V.pullback hf).RestrictedFull (B := A) T ↔ V.RestrictedFull (hf.imageClosure T) := by
  let P := AnchorSpread.piece A T
  have he : (hf.comp P.regular).imageClosure (whole P.B.X) = hf.imageClosure T := by
    apply SetLike.coe_injective
    change closure ((f ∘ P.val) '' univ) = _
    rw [image_univ, P.closure_projection hf]
  exact (V.restrictedFull_iff (hf.comp P.regular) he (Classical.arbitrary P.B.X)).symm

end
end ZilberPink.Coordinates.Variation

namespace ZilberPink.Coordinates.Variation
open Function Set EndHodge
noncomputable section
variable {A B C : ModelObj} {r : ℕ} (V : Variation B.M r)

/-- On the chosen smooth open of W, every element of the ambient
monodromy Lie algebra commuting with the restricted monodromy Lie
algebra preserves the Hodge filtration. -/
def CentralizerPreservesFlag (W : Subvariety B.X) : Prop :=
  let P := AnchorSpread.piece B W
  ∀ x : P.B.X, lieSpace (V.rational_algebraicMonodromy (P.val x)) ⊓
    (V.pullback P.regular).monodromyCentralizer x ≤ parabolicSpace V.label (V.H (P.val x) (P.val x))

variable {V} {W : Subvariety B.X}

/-- Full infinitesimal monodromy on the member suffices because its
Hodge grading belongs to the restricted Lie algebra. -/
theorem RestrictedFull.preservesFlag (h : V.RestrictedFull (B := B) W) :
    V.CentralizerPreservesFlag (B := B) W := by
  let P := AnchorSpread.piece B W
  let T := V.pullback P.regular
  intro x X hX
  have hb := (T.polarized x x (T.covers x)).basis
  have hf := (V.restrictedFull_iff P.regular P.image_of_whole x).mp h
  have hm : T.pointLieSpace x ≤ lieSpace (T.rational_algebraicMonodromy x) :=
    lieSpace_mono (T.markedGroup_rational (T.covers x)) (T.rational_algebraicMonodromy x)
      ((pointGroup_le _ _ _ (T.rational_genericGroup P.B.smooth x) (T.torus_subset_genericGroup x)).trans hf.generic_le)
  have hd : grade T.weight T.label (T.H x x) ∈ T.pointLieSpace x := grade_mem_lie _ _ _ hb
  exact parabolic_of_commute_grade hb X (hX.2 _ (hm hd)).symm.eq

end
end ZilberPink.Coordinates.Variation

/-! ## Restricted monodromy and filtration tests in the endomorphism variation -/

namespace ZilberPink.Coordinates.Variation
open Set EndHodge
open private QuadraticLie.ad_bracket from ZilberPink.HodgeHeight.Grading
open scoped Matrix.Norms.Elementwise
noncomputable section

variable {A B : ModelObj} {r : ℕ} (V : Variation B.M r)

/-- Conjugation carries the loop matrices onto the endomorphism loop
matrices. Its differential is therefore onto on algebraic monodromy. -/
private theorem end_monodromy (x : B.X) :
    (lieSpace (V.rational_algebraicMonodromy x)).map QuadraticLie.ad =
      lieSpace (V.endomorphisms.rational_algebraicMonodromy x) := by
  have hG := V.rational_algebraicMonodromy x
  have hH := V.endomorphisms.rational_algebraicMonodromy x
  have he : (fderiv ℂ (action (r := r)) 1).toLinearMap = QuadraticLie.ad := by
    exact LinearMap.ext (fun X => fderiv_action_apply X)
  rw [←he]
  apply (regularHom hG).map_lieSpace_of_dominant hG hH
  · refine hH.mapsTo_frameClosure (regularHom hG).regular
      (by rintro _ ⟨e, _, rfl⟩; exact e.det_left_ne_zero) (fun _ ht => action_det_ne ht.1) ?_
    rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
    rw [←V.end_transport γ]
    exact mem_matrixClosure _ ⟨γ, rfl⟩
  intro T hT
  apply MatrixWords.affine_mono _ hT.2
  rintro _ ⟨_, ⟨γ, rfl⟩, rfl⟩
  exact ⟨_, mem_matrixClosure _ ⟨γ, rfl⟩, (V.end_transport γ).symm⟩

theorem weakDefect_endomorphisms :
    HorizontalDimension.weakDefect (B := B) V.endomorphisms = HorizontalDimension.weakDefect (B := B) V := by
  funext W
  let P := AnchorSpread.piece B W
  let x := Classical.arbitrary P.B.X
  let U := V.pullback P.regular
  suffices U.endomorphisms.monodromyOrbitRank x = U.monodromyOrbitRank x by
    exact congrArg (· - sdim W) this
  unfold monodromyOrbitRank
  rw [←end_monodromy (B := P.B) U x]
  apply Filtered.rank_map_of_iff
  exact fun X _ => ad_mem_parabolic_iff (U.polarized x x (U.covers x)).basis X

/-- Conjugation kills scalar matrices, but a central element of the
derived generic Lie algebra must vanish. -/
private theorem commute_of_ad {x : B.X} {X Y : Mat r}
    (hx : X ∈ lieSpace (V.rational_algebraicMonodromy x))
    (hy : Y ∈ lieSpace (V.rational_algebraicMonodromy x))
    (h : Commute (QuadraticLie.ad X) (QuadraticLie.ad Y)) : Commute X Y := by
  have hz : ad (X*Y-Y*X) = 0 := (QuadraticLie.ad_bracket X Y).trans (sub_eq_zero.mpr h.eq)
  apply sub_eq_zero.mp
  apply V.eq_zero_of_central_derived x B.smooth
    (bracket_mem_derivedSpan (V.lie_algebraicMonodromy_le B.smooth x hx) (V.lie_algebraicMonodromy_le B.smooth x hy))
  intro T _
  have he := congrArg unpack (ad_mulVec_pack (X*Y-Y*X) T)
  rw [hz, Matrix.zero_mulVec, unpack_pack] at he
  exact (sub_eq_zero.mp he.symm).symm

end
end ZilberPink.Coordinates.Variation

namespace ZilberPink.Coordinates.Variation
open Set EndHodge
open private QuadraticLie.ad_bracket from ZilberPink.HodgeHeight.Grading
noncomputable section

variable {A B C : ModelObj} {r : ℕ} (V : Variation B.M r)

/-- On a chosen smooth open of the member, bound the orbit dimension
of the ambient monodromy directions commuting with its monodromy. -/
def CentralizerRankLE (W : Subvariety B.X) (q : ℤ) : Prop :=
  let P := AnchorSpread.piece B W
  ∀ x : P.B.X, V.commutingRank (A := P.B) (B := B) P.regular x ≤ q

theorem commutingRank_endomorphisms {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f) (x : A.X) :
    V.endomorphisms.commutingRank (A := A) (B := B) hf x = V.commutingRank (A := A) (B := B) hf x := by
  have he : lieSpace (V.endomorphisms.rational_algebraicMonodromy (f x)) ⊓
      (V.endomorphisms.pullback hf).monodromyCentralizer x =
      (lieSpace (V.rational_algebraicMonodromy (f x)) ⊓
        (V.pullback hf).monodromyCentralizer x).map QuadraticLie.ad := by
    rw [←end_monodromy V (f x)]
    apply le_antisymm
    · rintro _ ⟨⟨Y, hy, rfl⟩, hc⟩
      refine ⟨Y, ⟨hy, fun X hx => commute_of_ad V (V.lie_monodromy_pullback_le hf x hx) hy (hc _ ?_)⟩, rfl⟩
      change QuadraticLie.ad X ∈ lieSpace ((V.pullback hf).endomorphisms.rational_algebraicMonodromy x)
      rw [←end_monodromy (B := A) (V.pullback hf) x]
      exact ⟨X, hx, rfl⟩
    rintro _ ⟨Y, hY, rfl⟩
    refine ⟨⟨Y, hY.1, rfl⟩, fun X hX => ?_⟩
    change X ∈ lieSpace ((V.pullback hf).endomorphisms.rational_algebraicMonodromy x) at hX
    rw [←end_monodromy (B := A)] at hX
    obtain ⟨Z, hZ, rfl⟩ := hX
    apply sub_eq_zero.mp
    change QuadraticLie.ad Z * QuadraticLie.ad Y - QuadraticLie.ad Y * QuadraticLie.ad Z = 0
    rw [←QuadraticLie.ad_bracket, (hY.2 Z hZ).eq, sub_self, map_zero]
  unfold commutingRank
  rw [he]
  apply Filtered.rank_map_of_iff
  exact fun X _ => ad_mem_parabolic_iff (V.polarized _ _ (V.covers _)).basis X

variable {V} {W : Subvariety B.X} {q : ℤ}

theorem CentralizerRankLE.endomorphisms (h : V.CentralizerRankLE W q) :
    V.endomorphisms.CentralizerRankLE (B := B) W q :=
  fun x => (V.commutingRank_endomorphisms (AnchorSpread.piece B W).regular x).trans_le (h x)

theorem CentralizerRankLE.exists_on_image (h : V.CentralizerRankLE W q)
    {g : C.X → B.X} (hg : C.M.RegularInCharts B.M g) (he : hg.imageClosure (whole C.X) = W) :
    ∃ y : C.X, V.commutingRank (A := C) (B := B) hg y ≤ q := by
  let P := AnchorSpread.piece B W
  have hd : closure (range g) = (W : Set B.X) := by
    rw [←he]
    change closure (range g) = closure (g '' univ)
    rw [image_univ]
  obtain ⟨D, u, v, hu, hv, ht, eq⟩ := hg.exists_dominant_lift_of_dense P.regular (P.dense_preimage hd)
  let z := Classical.arbitrary D.X
  have ee : (V.pullback hg).pullback hu = (V.pullback P.regular).pullback hv :=
    V.pullback_comp_eq hg hu (P.regular.comp hv) eq
  have hi : lieSpace ((V.pullback P.regular).rational_algebraicMonodromy (v z)) ≤
      lieSpace ((V.pullback hg).rational_algebraicMonodromy (u z)) := by
    rw [←(V.pullback P.regular).pullback_monodromy_lie_of_dense hv ht z, ←ee]
    exact (V.pullback hg).lie_monodromy_pullback_le hu z
  have hvz : g (u z) = P.val (v z) := congrFun eq z
  refine ⟨u z, le_trans ?_ (h (v z))⟩
  let cost (w : B.X) := Filtered.rank (parabolicSpace V.label (V.H w w))
    (lieSpace (V.rational_algebraicMonodromy w) ⊓ (V.pullback hg).monodromyCentralizer (u z))
  change cost (g (u z)) ≤ _
  rw [hvz]
  exact Filtered.rank_mono _ (fun _ ht => ⟨ht.1, fun L hL => ht.2 L (hi hL)⟩)

end
end ZilberPink.Coordinates.Variation

namespace ZilberPink.Coordinates.Variation
open Set HorizontalDimension
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

/-- The contracted period map has moving orbit dimension bounded
by the commuting rank of the member on the original base. -/
theorem bound_family_rank (hw : V.weight = 0) {F : FlatFamily (B := B) V} {W : Subvariety B.X}
    (h : F.Realizes W) {q : ℤ} (hW : V.CentralizerRankLE W q) (y : F.piece.B.X) :
    F.system.V.monodromyOrbitRank y ≤ q := by
  obtain ⟨T, he, _, hp, _⟩ := h
  let P := AnchorSpread.piece F.piece.B T
  let L := V.pullback F.piece.regular
  let f := F.piece.regular.comp P.regular
  have he' : f.imageClosure (whole P.B.X) = W := by
    rw [←he]
    apply SetLike.coe_injective
    change closure ((F.piece.val ∘ P.val) '' univ) = _
    rw [image_univ, P.closure_projection F.piece.regular]
  obtain ⟨x, hx⟩ := hW.exists_on_image f he'
  have hc : L.commutingRank (A := P.B) (B := F.piece.B) P.regular x ≤ q := by
    refine le_trans ?_ hx
    unfold commutingRank
    exact Filtered.rank_mono _ (fun _ hX => ⟨V.lie_monodromy_pullback_le F.piece.regular (P.val x) hX.1, hX.2⟩)
  have ht : (F.system.V.pullback P.regular).data.p (whole P.B.X) = 0 := by
    rw [F.system.V.pullback_period P.regular F.piece.B.smooth _, P.image_of_whole, hp]
  rw [F.system.V.monodromyOrbitRank_constant y (P.val x)]
  exact (F.represents.rank_of_contracted (hw.trans F.system.weight.symm) P.regular ht x).trans hc

private theorem finite_rank_one_weight_zero (hw : V.weight = 0) {z : B.X}
    (hn : NeatLevel (V.monodromyGroup z)) {Y : Set B.X} (hc : IsClosed Y) :
    {W ∈ optima (weakDefect (B := B) V) (inside Y) | V.CentralizerRankLE (B := B) W 1}.Finite := by
  letI := B.M.noetherian
  have h (Z : Subvariety B.X) :
      {W ∈ optima (weakDefect (B := B) V) (inside (Z : Set B.X)) | V.CentralizerRankLE (B := B) W 1}.Finite := by
    obtain ⟨F, hY, hF⟩ := finite_ranked_families V hn Z
    refine (F.finite_toSet.image FlatFamily.input).subset ?_
    rintro W ⟨ho, hr⟩
    obtain ⟨A, ha, he, ht⟩ := hF W ho
    have hy : W ≤ A.input := by
      obtain ⟨T, hT, _⟩ := he
      have hg : A.piece.regular.imageClosure T ≤ A.piece.regular.imageClosure (whole A.piece.B.X) :=
        closure_mono (image_mono (le_whole T))
      rwa [hT, A.piece.image_of_whole] at hg
    rcases hy.eq_or_lt with hwe|hl
    · exact ⟨A, ha, hwe.symm⟩
    let x := Classical.arbitrary A.piece.B.X
    have hh := ho.2 A.input (hY A ha) hl
    have hd := sdim_strictMono B.smooth.1 hl
    have hm := V.bound_family_rank hw he hr x
    have hi := ht x
    unfold weakDefect at hh
    omega
  refine ((finite_maximalMembers_inside hc).biUnion fun Z _ => h Z).subset ?_
  rintro W ⟨ho, hf⟩
  obtain ⟨Z, hZ, hle⟩ := exists_maximal_inside hc ho.1
  exact mem_iUnion₂.mpr ⟨Z, hZ, optimal_restrict ho hle hZ.1, hf⟩

variable {z : B.X} {Y : Set B.X}

/-- Finiteness holds even if commuting directions account for one
parameter of motion. A weak optimum properly contained in its
chosen family input requires at least two such directions modulo
the flag stabilizer. -/
theorem finite_weak_optima_centralizer_one (hn : NeatLevel (V.monodromyGroup z)) (hc : IsClosed Y) :
    {W ∈ optima (weakDefect (B := B) V) (inside Y) | V.CentralizerRankLE W 1}.Finite := by
  have ht := finite_rank_one_weight_zero (B := B) V.endomorphisms rfl hn.endomorphisms hc
  rw [V.weakDefect_endomorphisms] at ht
  exact ht.subset fun _ hw => ⟨hw.1, hw.2.endomorphisms⟩

theorem finite_optima_centralizer_one (hn : NeatLevel (V.monodromyGroup z)) (hc : IsClosed Y) :
    {W ∈ optima V.data.e (inside Y) | V.CentralizerRankLE W 1}.Finite :=
  (V.finite_weak_optima_centralizer_one hn hc).subset fun _ hw => ⟨source_optima_subset_weak V _ hw.1, hw.2⟩

variable {V}

/-- Finiteness also holds if the criterion is tested on the arithmetic
envelope. The input and its optimal members can be transcendental. -/
theorem ArithmeticSpecials.finite_optima_envelope_centralizer_one (h : V.ArithmeticSpecials (B := B))
    (hb : B.M.StableOverAlgebraics) (hn : NeatLevel (V.monodromyGroup z)) (hc : IsClosed Y) :
    {W ∈ optima V.data.e (inside Y) | V.CentralizerRankLE (hb.envelope W) 1}.Finite :=
  h.finite_selected_envelopes hb _ (fun Z => V.finite_optima_centralizer_one hn Z.isClosed) hc

end
end ZilberPink.Coordinates.Variation

namespace ZilberPink.Coordinates.Variation
open Set HorizontalDimension
noncomputable section

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) {z : B.X} {Y : Set B.X}

/-- Among weak optima, only finitely many have all commuting
ambient monodromy directions in the Hodge flag stabilizer along the
smooth piece of the member. The weight is arbitrary. -/
theorem finite_weak_optima_centralizer (hn : NeatLevel (V.monodromyGroup z)) (hc : IsClosed Y) :
    {W ∈ optima (weakDefect (B := B) V) (inside Y) | V.CentralizerPreservesFlag W}.Finite := by
  refine (V.finite_weak_optima_centralizer_one hn hc).subset fun W hW => ⟨hW.1, ?_⟩
  intro x
  have hz := Filtered.rank_eq_zero_of_le (hW.2 x)
  unfold commutingRank
  rw [hz]
  exact zero_le_one

theorem finite_optima_centralizer (hn : NeatLevel (V.monodromyGroup z)) (hc : IsClosed Y) :
    {W ∈ optima V.data.e (inside Y) | V.CentralizerPreservesFlag W}.Finite :=
  (V.finite_weak_optima_centralizer hn hc).subset fun _ hw => ⟨source_optima_subset_weak V _ hw.1, hw.2⟩

variable {V}

/-- Finiteness also holds if the criterion is tested on the arithmetic
envelope. The input and its optimal members can be transcendental. -/
theorem ArithmeticSpecials.finite_optima_envelope_centralizer (h : V.ArithmeticSpecials (B := B))
    (hb : B.M.StableOverAlgebraics) (hn : NeatLevel (V.monodromyGroup z)) (hc : IsClosed Y) :
    {W ∈ optima V.data.e (inside Y) | V.CentralizerPreservesFlag (hb.envelope W)}.Finite :=
  h.finite_selected_envelopes hb _ (fun Z => V.finite_optima_centralizer hn Z.isClosed) hc

end
end ZilberPink.Coordinates.Variation
