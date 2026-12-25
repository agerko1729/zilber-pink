import ZilberPink.MovingPeriods.Criterion
import ZilberPink.PointBounds.Pairs
import ZilberPink.BKUReturnProductRank
import ZilberPink.BKUFrozenRank
import ZilberPink.OrbitLoss.Codimension
import ZilberPink.BKUJointBlocks

/-!
# A simple summand at either end of a pair

Assume full monodromy Lie algebra with no nonzero proper rational
ideal. If either point attains the generic Hodge orbit dimension and
the joint orbit dimension is strictly smaller than the sum of the
two individual dimensions, all three dimensions agree.
-/

namespace ZilberPink.Coordinates.FrozenOne

open Set RankSections WeightedVariation ModelConjugation OrbitLoss
open private Variation.frozenPair_lower from ZilberPink.Geometric.Families
noncomputable section

variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w) {z u x : B.X}
  (hf : W.V.FullMonodromyLie B.smooth z)
  (hs : NoProperRationalIdeal (lieSpace (W.V.rational_algebraicMonodromy z)))
local notation "E" => whole B.X
local notation "C" => B.product B
local notation "J" => WeightedVariation.V (W.externalPair (A:=B) (B:=B) W)
local notation "k" => W.V.data.a E

include hf hs in
private theorem full_left (hu : W.V.pointOrbitRank u = k)
    (hl : (W.V.frozenPair u).pointOrbitRank x < W.V.pointOrbitRank u + W.V.pointOrbitRank x) :
    W.V.pointOrbitRank x = k ∧ (W.V.frozenPair u).pointOrbitRank x = k := by
  let U := W.freeze x
  have he := PairLoss.simple_increment (B:=B) W U hf hs hu
  change (W.V.frozenPair u).pointOrbitRank x - W.V.pointOrbitRank x = 0 ∨
    (W.V.frozenPair u).pointOrbitRank x - W.V.pointOrbitRank x = k at he
  have ht := (MovingField.left W U).orbit_le (point u)
  rw [Variation.domain_point,Variation.domain_point] at ht
  change W.V.pointOrbitRank u ≤ (W.V.frozenPair u).pointOrbitRank x at ht
  have hx := (W.V.domain_isGreatest E).2 ⟨x,mem_univ x,rfl⟩
  omega

include hf hs in
theorem full_pair (hu : W.V.pointOrbitRank u = k ∨ W.V.pointOrbitRank x = k)
    (hl : (W.V.frozenPair u).pointOrbitRank x < W.V.pointOrbitRank u + W.V.pointOrbitRank x) :
    W.V.pointOrbitRank u = k ∧ W.V.pointOrbitRank x = k ∧ (W.V.frozenPair u).pointOrbitRank x = k := by
  rcases hu with h|h
  · exact ⟨h,full_left W hf hs h hl⟩
  rw [W.V.frozenPair_rank_swap x u,add_comm (W.V.pointOrbitRank u)] at hl
  obtain ⟨ha,hb⟩ := full_left W hf hs h hl
  exact ⟨ha,h,(W.V.frozenPair_rank_swap x u).trans hb⟩

private def image (b : Bool) (Z : Subvariety (B.product B).X) : Subvariety B.X :=
  (Secants.regular_side B b).imageClosure Z

private theorem mem_image_side {Z : Subvariety (B.product B).X} {t : (B.product B).X}
    (ht : t ∈ (Z : Set (B.product B).X)) (b : Bool) : Secants.side B b t ∈ (image (B:=B) b Z : Set B.X) :=
  subset_closure (mem_image_of_mem _ ht)

private theorem image_max {Z : Subvariety (B.product B).X} {p : (B.product B).X}
    (hp : p ∈ (Z : Set (B.product B).X)) (hm : ∀ b, W.V.pointOrbitRank (Secants.side B b p) = k) (b : Bool) :
    W.V.data.a (image (B:=B) b Z) = k :=
  le_antisymm (W.V.domain_mono (le_whole _))
    ((W.V.domain_isGreatest _).2 ⟨_,mem_image_side hp b,hm b⟩)

include hf in
private theorem square_rank : (J).data.a (whole (C).X) = k + k := by
  have := W.V.productSum_domain_left W.V rfl hf.orbitFromMonodromy E
  rw [B.M.productVariety_whole B.M] at this
  exact (Variation.directSum_rank_comm (B:=C) (W.V.pullback (B.M.regular_snd B.M))
    (W.V.pullback (B.M.regular_fst B.M)) rfl _).trans this

include hf hs in
private theorem proper_rank {Z : Subvariety (B.product B).X} {p : (B.product B).X}
    (hp : p ∈ (Z : Set (B.product B).X)) (hm : ∀ b, W.V.pointOrbitRank (Secants.side B b p) = k)
    (hZ : Z ∈ properSpecial (B:=C) (J)) : (J).data.a Z = k := by
  let L : WeightedVariation (B.product B).M w := pullback (B.M.regular_fst B.M) W
  let R : WeightedVariation (B.product B).M w := pullback (B.M.regular_snd B.M) W
  obtain ⟨t,ht,he⟩ := ((J).domain_isGreatest Z).1
  have h (b : Bool) : (W.V.pullback (Secants.regular_side B b)).data.a Z = k :=
    ((W.V.pullback_ranks _ B.smooth Z).2).trans (image_max W hp hm b)
  have hl : W.V.pointOrbitRank t.fst = k :=
    ((MovingField.left L R).max_of_max (C).smooth ht he).trans (h true)
  have hr : W.V.pointOrbitRank t.snd = k :=
    ((MovingField.right L R).max_of_max (C).smooth ht he).trans (h false)
  have hd := (J).domain_lt_of_special_smooth (C).smooth hZ.1 hZ.2
  rw [square_rank W hf] at hd
  change (W.V.frozenPair t.fst).pointOrbitRank t.snd = _ at he
  exact he.symm.trans (full_left W hf hs hl (by omega)).2

/-- A positive-dimensional joint rank witness cannot have one
constant projection if neither endpoint lies on a positive-dimensional
subvariety of period dimension zero. -/
private theorem image_pos {Z : Subvariety (B.product B).X} {p : (B.product B).X}
    (hp : p ∈ (Z : Set (B.product B).X)) (hm : ∀ b, W.V.pointOrbitRank (Secants.side B b p) = k)
    (ht : ∀ b (Y : Subvariety B.X), Secants.side B b p ∈ (Y : Set B.X) → 0 < sdim Y → 0 < W.V.data.p Y)
    (hd : 0 < sdim Z) (hZ : (J).data.a Z = k) (b : Bool) : 0 < W.V.data.p (image (B:=B) b Z) := by
  apply ht b _ (mem_image_side hp b)
  let y := Secants.side B b p
  rcases (show point y ≤ image (B:=B) b Z from singleton_subset_iff.mpr (mem_image_side hp b)).eq_or_lt with he|he
  swap
  · exact (B.point_dim y).symm.trans_lt (sdim_strictMono B.smooth.1 he)
  have hc (t) (h : t ∈ (Z : Set (B.product B).X)) : Secants.side B b t = y := by
    have ha := mem_image_side h b
    rwa [←he] at ha
  let g := Secants.regular_side B (!b)
  let Y := g.imageClosure Z
  have hdim : sdim Y = sdim Z := g.sdim_imageClosure_eq_of_injOn Z (by
    intro i hi j hj hij
    have h := (hc i hi).trans (hc j hj).symm
    cases b
    · exact ProjectiveModel.Product.ext hij h
    exact ProjectiveModel.Product.ext h hij)
  have hy := ht (!b) Y (mem_image_side hp (!b)) (hdim.symm ▸ hd)
  have hl := Variation.frozenPair_lower (B:=B) W.V y Y
  have hr := (W.V.restrictedMonodromyRank_bounds (A:=B) Y).1
  let V := W.V.frozenPair y
  have hu : V.data.a Y ≤ (J).data.a Z := by
    rw [←(V.pullback_ranks g B.smooth Z).2]
    obtain ⟨t,ht',hh⟩ := ((V.pullback g).domain_isGreatest Z).1
    have ha : (V.pullback g).pointOrbitRank t = (J).pointOrbitRank t := by
      change (W.V.frozenPair y).pointOrbitRank (Secants.side B (!b) t) =
        (W.V.frozenPair t.fst).pointOrbitRank t.snd
      rw [←hc t ht']
      cases b
      · exact W.V.frozenPair_rank_swap _ _
      rfl
    exact hh.symm.le.trans (ha.le.trans (((J).domain_isGreatest Z).2 ⟨t,ht',rfl⟩))
  rw [hZ] at hu
  change W.V.pointOrbitRank y + _ ≤ V.data.a Y at hl
  have h : W.V.pointOrbitRank y = k := hm b
  omega

include hf hs in
private theorem motion_of_pos {Z : Subvariety (B.product B).X} {p : (B.product B).X}
    (hp : p ∈ (Z : Set (B.product B).X)) (hm : ∀ b, W.V.pointOrbitRank (Secants.side B b p) = k)
    (ht : ∀ b (Y : Subvariety B.X), Secants.side B b p ∈ (Y : Set B.X) → 0 < sdim Y → 0 < W.V.data.p Y)
    (hd : 0 < sdim Z) (hZ : (J).data.a Z = k) : k ≤ sharedRank (B:=B) W Z := by
  have he (b : Bool) : (W.V.pullback (Secants.regular_side B b)).restrictedMonodromyRank (A:=C) Z = k := by
    rw [W.V.pullback_restrictedMonodromyRank]
    exact (W.V.restricted_rank_of_simple hs (image_max W hp hm b) (image_pos W hp hm ht hd hZ b)).trans
      (hf.orbitFromMonodromy.at_point z)
  have hr := ((J).restrictedMonodromyRank_bounds (A:=C) Z).2
  rw [hZ] at hr
  change k ≤ (W.V.pullback (Secants.regular_side B true)).restrictedMonodromyRank (A:=C) Z +
    (W.V.pullback (Secants.regular_side B false)).restrictedMonodromyRank (A:=C) Z -
    (J).restrictedMonodromyRank (A:=C) Z
  rw [he,he]
  omega

include hf hs in
/-- Without sufficient shared motion, a pair with linked orbit
dimensions and at least one generic endpoint is itself maximal
among proper special subvarieties of the square. -/
theorem isolated_linked_pair (hn : sdim E < k)
    (ht : ∀ Y : Subvariety B.X, (u ∈ (Y : Set B.X) ∨ x ∈ (Y : Set B.X)) →
      0 < sdim Y → 0 < W.V.data.p Y)
    (hg : W.V.pointOrbitRank u = k ∨ W.V.pointOrbitRank x = k)
    (hl : (W.V.frozenPair u).pointOrbitRank x < W.V.pointOrbitRank u + W.V.pointOrbitRank x)
    (ho : ¬ SharedMotion (B:=B) W u x) :
    point (Secants.pair B u x) ∈ maximalMembers (properSpecial (B:=C) (J)) ∧ 2 * sdim E ≤ k := by
  obtain ⟨hu,hx,hr⟩ := full_pair W hf hs hg hl
  let p := Secants.pair B u x
  have hm (b : Bool) : W.V.pointOrbitRank (Secants.side B b p) = k := by
    cases b
    · exact hx
    exact hu
  have only (Z : Subvariety (B.product B).X) (hZ : Z ∈ properSpecial (B:=C) (J)) : ¬ point p < Z := by
    intro he
    have hp : p ∈ (Z : Set (B.product B).X) := he.le rfl
    have hd := ((C).point_dim p).symm.trans_lt (sdim_strictMono (C).smooth.1 he)
    have h := motion_of_pos W hf hs hp hm (fun b Y hy => ht Y (by
      cases b
      · exact .inr hy
      exact .inl hy)) hd (proper_rank W hf hs hp hm hZ)
    exact ho ⟨Z,hp,hn.trans_le h⟩
  have hpt : (J).data.a (point p) = k := ((J).domain_point p).trans hr
  obtain ⟨Z,hZ,hp,he⟩ := (J).exists_special_above (C).smooth.1 (point p)
  have hpr : Z ∈ properSpecial (B:=C) (J) := by
    refine ⟨hZ,lt_of_le_of_ne (le_whole _) ?_⟩
    intro h
    have := (J).domain_eq_smooth (C).smooth hp he.symm
    rw [h,hpt,square_rank W hf] at this
    omega
  have h := hp.eq_or_lt.resolve_right (only Z hpr)
  subst Z
  refine ⟨⟨hpr,only⟩,?_⟩
  have hd := ((J).data_bounds (C).smooth).codim_le hZ (le_whole (point p))
  change sdim (whole (B.product B).X) - sdim (point p) ≤ (J).data.a (whole (C).X) - (J).data.a (point p) at hd
  have hdim : sdim (whole (C).X) = sdim E + sdim E :=
    (congrArg sdim (B.M.productVariety_whole B.M).symm).trans (B.M.sdim_productVariety B.M E E)
  rw [square_rank W hf,hpt,(C).point_dim,hdim] at hd
  omega

private theorem moves_through (hx : x ∈ optimalPoints (W.V.frozenPair u) E)
    {Y : Subvariety B.X} (hy : x ∈ (Y : Set B.X)) (hd : 0 < sdim Y) : 0 < W.V.data.p Y := by
  let V := W.V.frozenPair u
  have hr := relative_of_optimal (show x ∈ optimalPoints V Y from
    optimal_restrict hx (singleton_subset_iff.mpr hy) (le_whole _))
  have h := CodimensionTest.relative_fiber V hr.1 hr.2
  rw [B.point_dim,V.period_point,sub_self,show V.data.p Y = W.V.data.p Y from
    congrFun (ShortPower.period_frozenPair (A:=B) W u) Y] at h
  omega

include hf hs in
/-- Optimality of both points against the other frozen fiber gives
the period hypothesis at each end. No global immersion is needed. -/
theorem isolated_optimal_pair (hd : 0 < sdim E)
    (hx : x ∈ optimalPoints (W.V.frozenPair u) E) (hu : u ∈ optimalPoints (W.V.frozenPair x) E)
    (hg : W.V.pointOrbitRank u = k ∨ W.V.pointOrbitRank x = k)
    (ho : ¬ SharedMotion (B:=B) W u x) :
    point (Secants.pair B u x) ∈ maximalMembers (properSpecial (B:=C) (J)) ∧ 2 * sdim E ≤ k := by
  have drop {a b : B.X} (h : b ∈ optimalPoints (W.V.frozenPair a) E) :
      (W.V.frozenPair a).pointOrbitRank b < W.V.pointOrbitRank a + k - sdim E := by
    have ht := h.2 E Subset.rfl (lt_of_le_of_ne h.1 (ne_of_apply_ne sdim ((B.point_dim b).trans_lt hd).ne))
    rwa [Variation.source_defect_point,defect_of_full W a (hf.at_point a)] at ht
  have hr := drop hx
  have ht := drop hu
  rw [W.V.frozenPair_rank_swap u x] at ht
  have hl : (W.V.frozenPair u).pointOrbitRank x < W.V.pointOrbitRank u + W.V.pointOrbitRank x := by omega
  obtain ⟨ha,hb,hc⟩ := full_pair W hf hs hg hl
  exact isolated_linked_pair W hf hs (by omega) (fun _ hY hd' =>
    hY.elim (fun hy => moves_through W hu hy hd') (fun hy => moves_through W hx hy hd')) hg hl ho

end
end ZilberPink.Coordinates.FrozenOne

namespace ZilberPink.Coordinates.BKU
open Set FrozenOne
noncomputable section
variable {B : ModelObj} (W : WeightedVariation B.M 0) (u : B.X)

/-- At every maximal-rank anchor satisfying these dimension and
simplicity conditions the remaining conjugation test is empty. -/
theorem simple_transportPoints_empty (h : ArithmeticSamples.Moving (B:=B) W u)
    (hs : NoProperRationalIdeal (lieSpace (W.V.rational_algebraicMonodromy u)))
    (hu : W.V.pointOrbitRank u = W.V.data.a (whole B.X))
    (hd : W.V.data.a (whole B.X) < 2 * sdim (whole B.X)) :
    transportPoints (B:=B) W u = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  rintro x ⟨hx,ho⟩
  exact hd.not_ge (isolated_optimal_pair W h.1 hs h.2.2.2.2.1 hx.1 hx.2.1 (.inl hu) ho).2

end
end ZilberPink.Coordinates.BKU

/-!
## Horizontal dimensions of projections

Projection to a summand is strict on the first horizontal step of a
graded Lie subspace. For a special subvariety of the direct sum
containing a point of maximal orbit dimension for each summand,
its codimension is at most the smaller horizontal dimension.
-/

namespace ZilberPink.Coordinates.OrbitLoss

open Set Matrix GradeProjection HodgeSum JointCentralizer
open private kill kill_cons kill_mem kill_entry indices mem_indices kill_filtration from ZilberPink.OrbitLoss.Filtration
noncomputable section
variable {r s : ℕ} {w : ℤ} {a : Fin r → ℤ} {F : Mat r} {H : Submodule ℂ (Mat r)}

/-- Delete the entries below the first horizontal step. The
projection preserves a subspace stable under the adjoint grading. -/
private theorem horizontal_part (hF : F.det ≠ 0)
    (hH : ∀ X ∈ H, bracket (grade w a F) X ∈ H) {X : Mat r} (hx : X ∈ H) :
    ∃ Y ∈ H ⊓ horizontalSpace a F, ∀ i j, a j ≤ a i + 1 →
      (F⁻¹ * Y * F) i j = (F⁻¹ * X * F) i j := by
  let ns := indices a (Ici (-1))
  let D := kill (bracket (grade w a F)) ns
  let f := D.restrict (show ∀ T ∈ H, D T ∈ H from fun _ ht => kill_mem hH ns ht)
  have hz {Z : H} (hZ : Z ∈ f.range) (i j) (hij : a j ≤ a i + 1) : sandwich F⁻¹ F Z.val i j = 0 := by
    obtain ⟨Y,rfl⟩ := hZ
    apply (kill_entry hF ns Y.val i j).mpr
    exact .inl ((mem_indices _ _ _).mpr (show -1 ≤ a i - a j by omega))
  have hker {Z : H} (hZ : Z ∈ f.ker) : Z.val ∈ horizontalSpace a F :=
    (kill_filtration w hF 1 _).mp (congrArg Subtype.val (show f Z = 0 from hZ))
  have hd : Disjoint f.range f.ker := by
    apply Submodule.disjoint_def.mpr
    intro Z hZ h'
    apply Subtype.ext
    apply sandwich_inj (isUnit_iff_ne_zero.mpr hF)
    ext i j
    change sandwich F⁻¹ F Z.val i j = sandwich F⁻¹ F 0 i j
    rw [map_zero,Matrix.zero_apply]
    exact (le_or_gt (a j) (a i + 1)).elim (hz hZ i j) (hker h' i j)
  have he := Submodule.eq_top_of_disjoint _ _ f.finrank_range_add_finrank_ker.ge hd
  obtain ⟨Z,hZ,Y,hY,h⟩ := Submodule.mem_sup.mp (show (⟨X,hx⟩ : H) ∈ f.range ⊔ f.ker by rw [he]; trivial)
  refine ⟨Y.val,⟨Y.property,hker hY⟩,fun i j hij => ?_⟩
  change sandwich F⁻¹ F Y.val i j = sandwich F⁻¹ F X i j
  rw [← show Z.val + Y.val = X from congrArg Subtype.val h,map_add,Matrix.add_apply,hz hZ i j hij,zero_add]

private theorem horizontal_image (hF : F.det ≠ 0)
    (hH : ∀ X ∈ H, bracket (grade w a F) X ∈ H)
    (b : Fin s → ℤ) (T : Mat s) (hT : T.det ≠ 0)
    (P : Mat r →ₗ[ℂ] Mat s) (e : Fin s → Fin r) (ha : ∀ i, a (e i) = b i)
    (hp : ∀ X ∈ H, ∀ i j, (T⁻¹ * P X * T) i j = (F⁻¹ * X * F) (e i) (e j)) :
    (H ⊓ horizontalSpace a F).map P = H.map P ⊓ horizontalSpace b T := by
  have hh (X) (hx : X ∈ H ⊓ horizontalSpace a F) : P X ∈ horizontalSpace b T := by
    intro i j hij
    rw [hp X hx.1]
    exact hx.2 _ _ (by rwa [ha,ha])
  apply le_antisymm
  · rintro _ ⟨X,hx,rfl⟩
    exact ⟨Submodule.mem_map_of_mem hx.1,hh X hx⟩
  rintro _ ⟨⟨X,hx,rfl⟩,ht⟩
  obtain ⟨Y,hy,he⟩ := horizontal_part hF hH hx
  refine ⟨Y,hy,sandwich_inj (isUnit_iff_ne_zero.mpr hT) ?_⟩
  ext i j
  change (T⁻¹ * P Y * T) i j = (T⁻¹ * P X * T) i j
  rcases le_or_gt (b j) (b i + 1) with hij|hij
  · rw [hp Y hy.1,hp X hx]
    exact he _ _ (by rwa [ha,ha])
  exact (hh Y hy i j hij).trans (ht i j hij).symm

variable {B : ModelObj} (V : Variation B.M r) (W : Variation B.M s) (hw : V.weight = W.weight) (x : B.X)
local notation "U" => V.directSum W hw
local notation "L" => MTQuotient.l (projLeft r s)
local notation "R" => MTQuotient.l (projRight r s)
local notation "F₁" => V.H x x
local notation "F₂" => W.H x x
local notation "F₃" => Variation.H (U) x x

private theorem horizontal_bounds {G : Submodule ℂ (Mat (r+s))} (hG : Blocks G)
    (hg : ∀ X ∈ G, bracket (grade (U).weight (U).label F₃) X ∈ G) :
    let t := horizontalRank (U).label F₃ G
    let p := horizontalRank V.label F₁ (G.map L)
    let q := horizontalRank W.label F₂ (G.map R)
    p ≤ t ∧ q ≤ t ∧ t ≤ p + q := by
  have h₁ := (V.polarized x x (V.covers x)).basis
  have h₂ := (W.polarized x x (W.covers x)).basis
  have h₃ := ((U).polarized x x ((U).covers x)).basis
  let D := G ⊓ horizontalSpace (U).label F₃
  have he (X) (hx : X ∈ G) : (F₃)⁻¹ * X * F₃ =
      block ((F₁)⁻¹ * L X * F₁) ((F₂)⁻¹ * R X * F₂) := by
    conv_lhs => rw [hG X hx,show F₃ = block F₁ F₂ from rfl,block_inv h₁ h₂,block_mul,block_mul]
  have hl : D.map L = G.map L ⊓ horizontalSpace V.label F₁ :=
    horizontal_image h₃ hg V.label F₁ h₁ L (Fin.castAdd s) (Fin.append_left _ _) (by
      intro X hx i j
      rw [he X hx,block_ll])
  have hr : D.map R = G.map R ⊓ horizontalSpace W.label F₂ :=
    horizontal_image h₃ hg W.label F₂ h₂ R (Fin.natAdd r) (Fin.append_right _ _) (by
      intro X hx i j
      rw [he X hx,block_rr])
  have ht (X) (hx : X ∈ D) : X ∈ parabolicSpace (U).label F₃ ↔
      L X ∈ parabolicSpace V.label F₁ ∧ R X ∈ parabolicSpace W.label F₂ := by
    conv_lhs => rw [hG X hx.1]
    exact block_mem_parabolic _ _ _ _ _ _
  obtain ⟨ha,hb⟩ := rank_bounds ht
  have hc := (rank_bounds (fun X hx => (ht X hx).trans and_comm)).1
  rw [hl] at ha
  rw [hl,hr] at hb
  rw [hr] at hc
  exact ⟨ha,hc,hb⟩

/-- Dimension of F⁻¹/F⁰ on the point Hodge Lie algebra. -/
def pointHorizontalRank {B : ModelObj} {r : ℕ} (V : Variation B.M r) (x : B.X) : ℤ :=
  horizontalRank V.label (V.H x x) (V.pointLieSpace x)

theorem pointHorizontalRank_le : pointHorizontalRank (B:=B) V x ≤ V.pointOrbitRank x :=
  Filtered.rank_mono _ inf_le_left

private theorem generic_eq (h : V.pointOrbitRank x = V.data.a (whole B.X)) :
    lieSpace (V.rational_genericGroup B.smooth x) = V.pointLieSpace x :=
  SetLike.coe_injective (congrArg lie
    (V.genericGroup_eq_of_max B.smooth (V.group_of_max_orbit_smooth B.smooth (mem_univ x) h)))

/-- At most the smaller horizontal dimension can be lost if
neither summand loses individual orbit dimension. -/
private theorem horizontal_loss (hv : V.pointOrbitRank x = V.data.a (whole B.X))
    (hw' : W.pointOrbitRank x = W.data.a (whole B.X)) :
    horizontalRank (U).label F₃ (lieSpace ((U).rational_genericGroup B.smooth x)) -
      horizontalRank (U).label F₃ ((U).pointLieSpace x) ≤ min (pointHorizontalRank (B:=B) V x) (pointHorizontalRank (B:=B) W x) := by
  let g := (U).rational_genericGroup B.smooth x
  let G := lieSpace g
  let H := (U).pointLieSpace x
  have h : H ≤ G := lieSpace_mono ((U).markedGroup_rational ((U).covers x)) g
    (pointGroup_le _ _ _ g ((U).torus_subset_genericGroup x))
  have ha := (U).grade_mem_markedLie ((U).covers x)
  have hb := generic_blocks V W hw x
  have ht := (horizontal_bounds V W hw x (G:=G) hb
    (fun _ hy => g.commutator_mem_lie (h ha) hy)).2.2
  obtain ⟨hp,hq,_⟩ := horizontal_bounds V W hw x (G:=H) (fun _ hy => hb _ (h hy))
    (fun _ hy => ((U).markedGroup_rational ((U).covers x)).commutator_mem_lie ha hy)
  let V' := V.asWeighted
  let W' : WeightedVariation B.M V.weight := ⟨s,W,hw.symm⟩
  obtain ⟨_,_,hl,_⟩ := (PairGain.left_chart V' W' x).projection rfl
  obtain ⟨_,_,hr,_⟩ := (PairGain.right_chart V' W' x).projection hw
  change H.map L = V.pointLieSpace x at hl
  change H.map R = W.pointLieSpace x at hr
  rw [hl] at hp
  rw [hr] at hq
  obtain ⟨he,he'⟩ := V.generic_projections W x hw
  change G.map L = _ at he
  change G.map R = _ at he'
  rw [he,he',generic_eq V x hv,generic_eq W x hw'] at ht
  change horizontalRank (U).label F₃ G - horizontalRank (U).label F₃ H ≤ _
  unfold pointHorizontalRank
  omega

private theorem horizontal_at_max (y : B.X)
    (hx : V.pointOrbitRank x = V.data.a (whole B.X)) (hy : V.pointOrbitRank y = V.data.a (whole B.X)) :
    pointHorizontalRank (B:=B) V y ≤ pointHorizontalRank (B:=B) V x := by
  obtain ⟨P,hi,hm,he⟩ := exists_transport_grading V x y
  rw [generic_eq V x hx,generic_eq V y hy] at hm
  let D := fun t => bracket (grade V.weight V.label (V.H t t))
  change ∀ T, P (D y T) = D x (P T) at he
  have eq (ns : List ℤ) (T : Mat r) : P (kill (D y) ns T) = kill (D x) ns (P T) := by
    induction ns with
    | nil => rfl
    | cons n ns ih => rw [kill_cons,kill_cons,map_sub,map_smul,he,ih]
  have hb (t) := (V.polarized t t (V.covers t)).basis
  have hp (T : Mat r) (l : ℤ) : P T ∈ filtrationSpace V.label (V.H x x) l ↔
      T ∈ filtrationSpace V.label (V.H y y) l := by
    rw [← kill_filtration V.weight (hb x),← kill_filtration V.weight (hb y),← eq,← map_zero P,hi.eq_iff,map_zero P]
  let S := V.pointLieSpace y ⊓ horizontalSpace V.label (V.H y y)
  unfold pointHorizontalRank horizontalRank
  rw [← filtrationSpace_zero V.label (hb y),← filtrationSpace_zero V.label (hb x)]
  have ha := Filtered.rank_map_of_iff P _ _ S (fun T _ => hp T 0)
  refine ha.ge.trans (Filtered.rank_mono _ ?_)
  rintro _ ⟨T,hT,rfl⟩
  exact ⟨hm hT.1,(hp T 1).mpr hT.2⟩

/-- The bound needs no assumption on the monodromy groups. -/
theorem pair_special_bound {Z : Subvariety B.X} (hz : Z ∈ (U).data.special) (hx : x ∈ (Z : Set B.X))
    (hv : V.pointOrbitRank x = V.data.a (whole B.X)) (hw' : W.pointOrbitRank x = W.data.a (whole B.X)) :
    sdim (whole B.X) - sdim Z ≤ min (pointHorizontalRank (B:=B) V x) (pointHorizontalRank (B:=B) W x) := by
  obtain ⟨y,hy,hj,hd⟩ := codimension_of_special (B:=B) (U) hz
  have max_rank {t : ℕ} (A : Variation B.M t) (ha : A.pointOrbitRank x = A.data.a (whole B.X))
      (h : (U).LocalHodgeRepresentation A) : A.pointOrbitRank y = A.data.a (whole B.X) :=
    (h.max_of_max B.smooth hy hj.2.1).trans (le_antisymm (A.domain_mono (le_whole _))
      ((A.domain_isGreatest Z).2 ⟨x,hx,ha⟩))
  have hu := max_rank V hv (V.directSum_quotient_left W hw).representation
  have ht := max_rank W hw' (V.directSum_quotient_right W hw).representation
  exact (hd.trans (horizontal_loss V W hw y hu ht)).trans
    (min_le_min (horizontal_at_max V x y hv hu) (horizontal_at_max W x y hw' ht))

open ModelConjugation
local notation "C" => B.product B
local notation "E" => whole B.X

/-- Both endpoints can be tested in their own markings. -/
theorem square_special_bound {w : ℤ} (W : WeightedVariation B.M w) {u x : B.X}
    {Z : Subvariety (B.product B).X} (hp : Secants.pair B u x ∈ (Z : Set (B.product B).X))
    (hz : Z ∈ (W.externalPair (A:=B) (B:=B) W).V.data.special)
    (hu' : W.V.pointOrbitRank u = W.V.data.a (whole B.X)) (hx' : W.V.pointOrbitRank x = W.V.data.a (whole B.X)) :
    2 * sdim (whole B.X) - sdim Z ≤ min (pointHorizontalRank (B:=B) W.V u) (pointHorizontalRank (B:=B) W.V x) := by
  let p := Secants.pair B u x
  let V (b : Bool) := W.V.pullback (Secants.regular_side B b)
  have hm (b : Bool) : (V b).pointOrbitRank p = (V b).data.a (whole (C).X) := by
    refine le_antisymm (((V b).domain_isGreatest _).2 ⟨p,mem_univ _,rfl⟩) ?_
    rw [show (V b).pointOrbitRank p = W.V.data.a E by cases b <;> assumption]
    exact ((W.V.pullback_ranks _ B.smooth _).2).le.trans (W.V.domain_mono (le_whole _))
  have hd := pair_special_bound (B:=C) (V true) (V false) rfl p hz hp (hm true) (hm false)
  have he' : sdim (whole (C).X) = sdim E + sdim E :=
    (congrArg sdim (B.M.productVariety_whole B.M).symm).trans (B.M.sdim_productVariety B.M E E)
  rw [he',← two_mul] at hd
  exact hd

end
end ZilberPink.Coordinates.OrbitLoss

namespace ZilberPink.Coordinates.BKU
open Set FrozenOne OrbitLoss ModelConjugation
noncomputable section
variable {B : ModelObj} (W : WeightedVariation B.M 0) (u : B.X)
local notation "E" => whole B.X
local notation "C" => B.product B

/-- The two horizontal dimensions constrain the remaining transport
problem even when the full orbit dimension is large. -/
theorem simple_transport_horizontal (h : ArithmeticSamples.Moving (B:=B) W u)
    (hs : NoProperRationalIdeal (lieSpace (W.V.rational_algebraicMonodromy u))) {x : B.X}
    (hx : x ∈ transportPoints (B:=B) W u)
    (hu : W.V.pointOrbitRank u = W.V.data.a E ∨ W.V.pointOrbitRank x = W.V.data.a E) :
    2 * sdim E ≤ min (pointHorizontalRank (B:=B) W.V u) (pointHorizontalRank (B:=B) W.V x) := by
  let p := Secants.pair B u x
  have hh := (isolated_optimal_pair W h.1 hs h.2.2.2.2.1 hx.1.1 hx.1.2.1 hu hx.2).1.1.1
  have he := hx.1.2.2.2
  have hu' : W.V.pointOrbitRank u = W.V.data.a E := by omega
  have hx' : W.V.pointOrbitRank x = W.V.data.a E := he.trans hu'
  have hd := square_special_bound (B:=B) W (Z:=point p) rfl hh hu' hx'
  rwa [(C).point_dim,sub_zero] at hd

end
end ZilberPink.Coordinates.BKU

namespace ZilberPink.Coordinates.FrozenOne
open Set RankSections OrbitLoss ModelConjugation
noncomputable section
variable {B : ModelObj} {w : ℤ} (V : WeightedVariation B.M w) {u x : B.X}
local notation "E" => whole B.X

/-- Under the horizontal bound, even one-sided optimality of a
maximal-rank partner forces shared motion if the anchor lies on
no positive-dimensional period-zero member. -/
theorem maximal_motion (hf : V.V.FullMonodromyLie B.smooth u)
    (hs : NoProperRationalIdeal (lieSpace (V.V.rational_algebraicMonodromy u))) (hd : 0 < sdim E)
    (hp : ∀ Y : Subvariety B.X, u ∈ (Y : Set B.X) → 0 < sdim Y → 0 < V.V.data.p Y)
    (hx : x ∈ optimalPoints (V.V.frozenPair u) E) (hg : V.V.pointOrbitRank x = V.V.data.a E)
    (hh : min (pointHorizontalRank (B:=B) V.V u) (pointHorizontalRank (B:=B) V.V x) < 2 * sdim E) :
    SharedMotion (B:=B) V u x := by
  have ho := hx.2 E Subset.rfl (lt_of_le_of_ne hx.1 (ne_of_apply_ne sdim ((B.point_dim x).trans_lt hd).ne))
  rw [Variation.source_defect_point,defect_of_full V u hf] at ho
  have hl : (V.V.frozenPair u).pointOrbitRank x < V.V.pointOrbitRank u + V.V.pointOrbitRank x := by omega
  obtain ⟨hu,_,ht⟩ := full_pair V hf hs (.inr hg) hl
  by_contra h
  have hz := (isolated_linked_pair V hf hs (by omega) (fun Y hy hd' =>
    hy.elim (fun h' => hp Y h' hd') (fun h' => moves_through V hx h' hd')) (.inr hg) hl h).1.1.1
  have hb := square_special_bound (B:=B) V (Z:=point (Secants.pair B u x)) rfl hz hu hg
  rw [(B.product B).point_dim,sub_zero] at hb
  exact hh.not_ge hb

end
end ZilberPink.Coordinates.FrozenOne
