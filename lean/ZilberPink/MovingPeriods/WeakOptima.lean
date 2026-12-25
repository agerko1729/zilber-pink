import ZilberPink.Geometric.Centralizer
import ZilberPink.MatchingLieCentral
import ZilberPink.GradingProjectorMarkCert
import ZilberPink.BKUAnchorCentralizerOrbit
import ZilberPink.AOIdeals
import ZilberPink.RestrictedLevelFinite
import ZilberPink.RestrictedLevelNeat

/-!
# Restricted monodromy on weakly optimal subvarieties

The projector denominators are bounded uniformly within a closed
input. At a point the restricted monodromy Lie algebra is zero.
-/

namespace ZilberPink.Coordinates.Dominant
open Set Matrix EndHodge GradingProjector
noncomputable section
variable {r : ℕ} {a : Fin r → ℤ} {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
  {B : Mat r} {S M : Submodule ℂ (Mat r)}

private theorem projector (hb : Polarized w a Q B) (hr : RationalSpace S)
    (hs : hodgeTorus w a B ⊆ normalizer S) :
    ∃ P : Projector (form Q) (subspace S),
      ∀ T ∈ hodgeTorus w a B, Commute P.val (action T) := by
  obtain ⟨P,hp⟩ := exists_projector (EndHodge.polarized hb) (subspace S)
    (fun σ v hv => hr σ (unpack v) hv) (by
      intro z hz v hv
      rw [← action_torusOperator w a hb.basis hz]
      change unpack ((pair _ _).mulVec v) ∈ S
      rw [unpack_mulVec]
      exact (hs (torusOperator_mem _ _ _ hb.basis hz)).2 _ hv)
  refine ⟨P, fun T hT => ?_⟩
  obtain ⟨z,hz,he⟩ := hT
  rw [(torusOperator_iff w a B hb.basis z _).mpr he, action_torusOperator w a hb.basis hz]
  exact hp z hz

private theorem fill (hb : Polarized w a Q B) (hm : RationalSpace M) (hr : RationalSpace S)
    (hs : hodgeTorus w a B ⊆ normalizer S) (hle : S ≤ M)
    (hc : ∀ X ∈ M, (∀ T ∈ lie (pointGroup w a B), Commute T X) → X ∈ S)
    (he : Filtered.rank (parabolicSpace a B) M ≤ Filtered.rank (parabolicSpace a B) S) :
    M = S := by
  obtain ⟨P,hp⟩ := projector hb hr hs
  let K := (P.val.mulVecLin.comp (unpackEquiv r).symm.toLinearMap).ker
  have hk : RationalSpace K := by
    intro σ X hx
    change P.val.mulVec (pack X) = 0 at hx
    change P.val.mulVec (σ ∘ pack X) = 0
    rw [← P.rational σ]
    funext i
    exact (σ.toRingHom.map_mulVec P.val (pack X) i).symm.trans (by simp [hx])
  have hkt : hodgeTorus w a B ⊆ normalizer K := by
    intro T ht
    refine ⟨(hs ht).1, fun X hx => ?_⟩
    change P.val.mulVec (pack X) = 0 at hx
    change P.val.mulVec (pack (T * X * T⁻¹)) = 0
    have hx' : pack (T * X * T⁻¹) = (action T).mulVec (pack X) := by
      rw [← pack_unpack ((action T).mulVec _), action, unpack_mulVec, unpack_pack]
    rw [hx', mulVec_mulVec, (hp T ht).eq, ← mulVec_mulVec, hx, mulVec_zero]
  have zero_of (X) (hx : X ∈ S) (hy : X ∈ K) : X = 0 := by
    change P.val.mulVec (pack X) = 0 at hy
    rw [P.fixes _ (by simpa using hx)] at hy
    exact (unpack_pack X).symm.trans (congrArg unpack hy)
  obtain ⟨W⟩ := exists_weights a
  let p := negative w B W
  have inv (L : Submodule ℂ (Mat r)) (ht : hodgeTorus w a B ⊆ normalizer L) : L.map p ≤ L := by
    rintro _ ⟨X,hx,rfl⟩
    unfold p
    rw [negative_apply]
    apply L.sum_mem
    intro k _
    apply L.smul_mem
    change torusOperator w a B (W.z k) * X * torusOperator w a B (W.z k)⁻¹ ∈ L
    rw [← torusOperator_inverse _ _ hb.basis (W.valid k)]
    exact (ht (torusOperator_mem _ _ _ hb.basis (W.valid k))).2 X hx
  have hpker : p.ker = parabolicSpace a B := negative_ker W hb.basis
  have eq : S.map p = M.map p := by
    apply Submodule.eq_of_le_of_finrank_le (Submodule.map_mono hle)
    have hm' := Filtered.map_add_kernel p M
    have hs' := Filtered.map_add_kernel p S
    rw [hpker] at hm' hs'
    unfold Filtered.rank at he
    omega
  have hF : M ⊓ K ≤ parabolicSpace a B := by
    rw [← hpker]
    intro X hx
    exact zero_of (p X) (inv S hs (eq.ge ⟨X,hx.1,rfl⟩)) (inv K hkt ⟨X,hx.2,rfl⟩)
  have hR : RationalSpace (M ⊓ K) := fun σ X hx => ⟨hm σ X hx.1,hk σ X hx.2⟩
  refine le_antisymm (fun X hx => ?_) hle
  let Y := unpack (P.val.mulVec (pack X))
  have hy : Y ∈ S := P.lands _
  have hxy : X-Y ∈ M ⊓ K := by
    refine ⟨M.sub_mem hx (hle hy), ?_⟩
    change P.val.mulVec (pack X - pack Y) = 0
    rw [mulVec_sub,P.fixes (pack Y) (by simpa using hy),show pack Y = _ from pack_unpack _,sub_self]
  have hxs := hc _ hxy.1 (fun _ ht => hR.commute_point_lie hb hF hxy ht)
  exact (sub_add_cancel X Y) ▸ S.add_mem hxs hy


variable {A D : ModelObj} (V : Variation D.M r)

def mon (x : D.X) := lieSpace (V.rational_algebraicMonodromy x)

private theorem normal_mon (x : D.X) :
    hodgeTorus V.weight V.label (V.H x x) ⊆ normalizer (mon V x) :=
  (V.torus_subset_genericGroup x).trans ((V.normalMonodromy_smooth D.smooth x).trans
    (V.rational_algebraicMonodromy x).groupNormalizer_le)

theorem mon_projector (x : D.X) :
    Nonempty (Projector (form (V.Q x)) (subspace (mon V x))) :=
  ⟨(projector (V.polarized x x (V.covers x))
    (GradingLie.rational_lie (V.rational_algebraicMonodromy x)) (normal_mon V x)).choose⟩

open private Variation.conjugate_mem_monodromyCentralizer from ZilberPink.BKUAnchorCentralizerIdentity in
/-- If all the residual orbit dimension is accounted for in the centralizer,
the restricted monodromy Lie algebra splits off as an ideal. -/
theorem split_of_rank {f : A.X → D.X} (hf : A.M.RegularInCharts D.M f) (x : A.X)
    (hg : (V.pullback hf).dimPointLie x = (V.pullback hf).data.g (whole A.X))
    (he : V.monodromyOrbitRank (f x) ≤
      (V.pullback hf).monodromyOrbitRank x + V.commutingRank (A:=A) (B:=D) hf x) :
    mon V (f x) = mon (V.pullback hf) x ⊔
      (mon V (f x) ⊓ (V.pullback hf).monodromyCentralizer x) := by
  let U := V.pullback hf
  let S := mon U x ⊔ (mon V (f x) ⊓ U.monodromyCentralizer x)
  have hN : RationalSpace (mon U x) := GradingLie.rational_lie _
  have hM : RationalSpace (mon V (f x)) := GradingLie.rational_lie _
  have hr : RationalSpace S := by
    intro σ X hx
    obtain ⟨Y,hy,Z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    rw [Matrix.map_add _ σ.map_add]
    exact Submodule.add_mem_sup (hN σ _ hy)
      ⟨hM σ _ hz.1, U.rational_monodromyCentralizer x σ _ hz.2⟩
  have hs : hodgeTorus U.weight U.label (U.H x x) ⊆ normalizer S := by
    intro T ht
    have hn := normal_mon U x ht
    have hm := normal_mon V (f x) ht
    refine ⟨hn.1, fun X hx => ?_⟩
    obtain ⟨Y,hy,Z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    rw [mul_add, add_mul]
    exact Submodule.add_mem_sup (hn.2 _ hy)
      ⟨hm.2 _ hz.1, Variation.conjugate_mem_monodromyCentralizer U x hn hz.2⟩
  have hle : S ≤ mon V (f x) := sup_le (V.lie_monodromy_pullback_le hf x) inf_le_left
  have hp : mon U x ≤ U.pointLieSpace x := by
    intro X hx
    have hh := U.lie_algebraicMonodromy_le A.smooth x hx
    change X ∈ lie (U.genericGroup x) at hh
    rwa [U.genericGroup_eq_of_max A.smooth hg] at hh
  apply fill (U.polarized x x (U.covers x)) hM hr hs hle
  · intro X hx hc
    exact (show mon V (f x) ⊓ U.monodromyCentralizer x ≤ S from le_sup_right)
      ⟨hx,fun _ ht => hc _ (hp ht)⟩
  · have hi := U.rank_monodromy_sup_centralizer x (mon V (f x))
    exact he.trans_eq hi.symm
end
end ZilberPink.Coordinates.Dominant

namespace ZilberPink.Coordinates.Dominant
open Set Function HorizontalDimension
noncomputable section
variable {A B D : ModelObj} {r : ℕ} {V : Variation B.M r} {α : Type*}

structure PathInvariant (V : Variation B.M r) (c : B.X → Submodule ℂ (Mat r) → α) : Prop where
  invariant : ∀ {x y : B.X} (γ : Path (B.M.point x) (B.M.point y)) {J K : Submodule ℂ (Mat r)},
    (V.transportChange γ).act '' (J : Set (Mat r)) = K → c x J = c y K

variable {c : B.X → Submodule ℂ (Mat r) → α} (hc : PathInvariant V c)
  {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)

include hc in
theorem PathInvariant.pull : PathInvariant (V.pullback hf) (fun x => c (f x)) := by
  constructor
  intro x y γ J K he
  rw [V.pullback_transportChange hf γ] at he
  exact hc.invariant (hf.onPath γ) he

private theorem mon_transport {x y : B.X} (γ : Path (B.M.point x) (B.M.point y)) :
    (V.transportChange γ).act '' (mon V x : Set (Mat r)) = mon V y := by
  let e := V.transportChange γ
  have he := V.transport_maps_algebraicMonodromy γ.symm
  rw [V.transportChange_symm] at he
  refine subset_antisymm (image_subset_iff.mpr (e.maps_lie (V.transport_maps_algebraicMonodromy γ))) ?_
  exact fun T ht => ⟨_,e.reverse.maps_lie he ht,e.act_reverse T⟩

include hc in
private theorem PathInvariant.same_base (x y : B.X) : c x (mon V x) = c y (mon V y) := by
  letI := B.M.pathConnected_points
  let γ := PathConnectedSpace.somePath (B.M.point x) (B.M.point y)
  exact hc.invariant γ (mon_transport γ)

def sample (V : Variation B.M r) (c : B.X → Submodule ℂ (Mat r) → α) (Y : Subvariety B.X) : α :=
  let P := AnchorSpread.piece B Y
  let x := Classical.arbitrary P.B.X
  c (P.val x) (mon (V.pullback P.regular) x)

include hc in
theorem PathInvariant.sample_eq {Y : Subvariety B.X} (he : hf.imageClosure (whole A.X) = Y) (x : A.X) :
    sample V c Y = c (f x) (mon (V.pullback hf) x) := by
  let P := AnchorSpread.piece B Y
  have hd : closure (range f) = (Y : Set B.X) := by
    rw [←he]
    change closure (range f) = closure (f '' univ)
    rw [image_univ]
  obtain ⟨D, u, v, hu, hv, ht, eq⟩ := hf.exists_dominant_lift_of_dense P.regular (P.dense_preimage hd)
  let z := Classical.arbitrary D.X
  have ee : (V.pullback hf).pullback hu = (V.pullback P.regular).pullback hv :=
    V.pullback_comp_eq hf hu (P.regular.comp hv) eq
  have hi : mon (V.pullback P.regular) (v z) = mon (V.pullback hf) (u z) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · unfold mon
      rw [←(V.pullback P.regular).pullback_monodromy_lie_of_dense hv ht z, ←ee]
      exact (V.pullback hf).lie_monodromy_pullback_le hu z
    · exact (V.monodromyDimension_eq_of_piece hf hd P (u z) (v z)).symm
  have hvz : f (u z) = P.val (v z) := congrFun eq z
  exact ((hc.pull P.regular).same_base _ (v z)).trans
    ((congrArg₂ c hvz.symm hi).trans ((hc.pull hf).same_base (u z) x))

include hc in
theorem PathInvariant.sample_image (Y : Subvariety A.X) :
    sample (V.pullback hf) (fun x => c (f x)) Y = sample V c (hf.imageClosure Y) := by
  let P := AnchorSpread.piece A Y
  have he : (hf.comp P.regular).imageClosure (whole P.B.X) = hf.imageClosure Y := by
    apply SetLike.coe_injective
    change closure ((f ∘ P.val) '' univ) = _
    rw [image_univ, P.closure_projection hf]
  exact (hc.sample_eq (hf.comp P.regular) he (Classical.arbitrary P.B.X)).symm

include hc in
theorem PathInvariant.finite_ideals :
    {b | ∃ (x : B.X) (J : Submodule ℂ (Mat r)), J ≤ mon V x ∧
      (∀ X ∈ mon V x, ∀ T ∈ J, X*T - T*X ∈ J) ∧ c x J = b}.Finite := by
  let z := Classical.arbitrary B.X
  let L := V.monodromyLie z
  let i := L.toSubmodule.subtype
  haveI := V.isSemisimple_monodromyLie B.smooth z
  haveI : Finite (LieIdeal ℂ L) := Arithmetic.finite_lie_ideals
  refine (finite_range (fun I : LieIdeal ℂ L => c z (I.toSubmodule.map i))).subset ?_
  rintro _ ⟨x,J,hj,hi,rfl⟩
  letI := B.M.pathConnected_points
  let γ := PathConnectedSpace.somePath (B.M.point z) (B.M.point x)
  let e := V.transportChange γ
  have hm : e.act '' (mon V z : Set (Mat r)) = mon V x := mon_transport γ
  let U := J.comap (sandwich e.l e.v)
  have hu : U ≤ mon V z := by
    intro X hx
    obtain ⟨Y,hy,he⟩ := hm.ge (hj hx)
    change e.act Y = e.act X at he
    have : Y = X := by simpa only [e.reverse_act] using congrArg e.reverse.act he
    rwa [this] at hy
  have hb : ∀ X ∈ mon V z, ∀ T ∈ U, X*T - T*X ∈ U := by
    intro X hx T ht
    change sandwich e.l e.v (X*T-T*X) ∈ J
    rw [map_sub]
    change e.act (X*T)-e.act (T*X) ∈ J
    rw [e.act_mul,e.act_mul]
    exact hi _ (hm.le ⟨X,hx,rfl⟩) _ ht
  let I : LieIdeal ℂ L :=
    { toSubmodule := U.comap i
      lie_mem := fun {X T} hT => hb X.val X.property T.val hT }
  have he : I.toSubmodule.map i = U := by
    refine le_antisymm (Submodule.map_comap_le _ _) fun X hx => ?_
    exact ⟨⟨X,hu hx⟩,hx,rfl⟩
  refine ⟨I, ?_⟩
  change c z (I.toSubmodule.map i) = _
  rw [he]
  apply hc.invariant γ
  refine subset_antisymm (image_subset_iff.mpr (fun X hx => hx)) fun X hx => ?_
  refine ⟨e.reverse.act X, ?_, e.act_reverse X⟩
  change e.act (e.reverse.act X) ∈ J
  rwa [e.act_reverse]


private theorem rank_end (U : Variation A.M r) (x : A.X) :
    U.endomorphisms.monodromyOrbitRank x = U.monodromyOrbitRank x := by
  have h := congrFun (U.weakDefect_endomorphisms (B:=A)) (whole A.X)
  unfold weakDefect at h
  have h' : U.endomorphisms.restrictedMonodromyRank (whole A.X) =
      U.restrictedMonodromyRank (whole A.X) := by omega
  have e : A.M.regular_id.imageClosure (whole A.X) = whole A.X := by
    apply SetLike.coe_injective
    change closure (id '' univ) = univ
    simp
  exact (U.endomorphisms.restrictedMonodromyRank_eq A.M.regular_id e x).symm.trans
    (h'.trans (U.restrictedMonodromyRank_eq A.M.regular_id e x))

include hc in
theorem PathInvariant.finite_neat {z : B.X} (hn : NeatLevel (V.monodromyGroup z))
    (Y : Subvariety B.X) : (sample V c '' optima (weakDefect V) (inside (Y : Set B.X))).Finite := by
  obtain ⟨F,_,hF⟩ := finite_ranked_families V.endomorphisms hn.endomorphisms Y
  let vals (A : FlatFamily (B:=B) V.endomorphisms) := {b | ∃ (x : A.piece.B.X)
    (J : Submodule ℂ (Mat r)), J ≤ mon (V.pullback A.piece.regular) x ∧
    (∀ X ∈ mon (V.pullback A.piece.regular) x, ∀ T ∈ J, X*T-T*X ∈ J) ∧ c (A.piece.val x) J = b}
  have hv : ∀ A ∈ F, (vals A).Finite := fun A _ => (hc.pull A.piece.regular).finite_ideals
  refine (F.finite_toSet.biUnion hv).subset ?_
  rintro _ ⟨W,hw,rfl⟩
  rw [V.weakDefect_endomorphisms] at hF
  obtain ⟨A,ha,⟨T,he,_,hp,_⟩,h⟩ := hF W hw
  let P := AnchorSpread.piece A.piece.B T
  let U := V.pullback A.piece.regular
  let D := U.pullback P.regular
  obtain ⟨x,_,hx⟩ := (D.group_isGreatest (whole P.B.X)).1
  have ht : (A.system.V.pullback P.regular).data.p (whole P.B.X) = 0 := by
    rw [A.system.V.pullback_period P.regular A.piece.B.smooth _, P.image_of_whole, hp]
  have hle := A.represents.rank_of_contracted A.system.weight.symm P.regular ht x
  change A.system.V.monodromyOrbitRank (P.val x) ≤
    U.endomorphisms.commutingRank (A:=P.B) (B:=A.piece.B) P.regular x at hle
  rw [U.commutingRank_endomorphisms] at hle
  have hh := h (P.val x)
  rw [V.endomorphisms.restrictedMonodromyRank_eq A.piece.regular A.piece.image_of_whole (P.val x),
    ←he, ←V.endomorphisms.pullback_restrictedMonodromyRank A.piece.regular T,
    (V.endomorphisms.pullback A.piece.regular).restrictedMonodromyRank_eq P.regular P.image_of_whole x] at hh
  change U.endomorphisms.monodromyOrbitRank (P.val x) =
    D.endomorphisms.monodromyOrbitRank x + A.system.V.monodromyOrbitRank (P.val x) at hh
  rw [rank_end U, rank_end D] at hh
  have heq := split_of_rank U P.regular x hx (hh.le.trans (add_le_add_right hle _))
  refine mem_iUnion₂.mpr ⟨A,ha,P.val x,mon D x,U.lie_monodromy_pullback_le P.regular x,?_,?_⟩
  · intro X hX Z hZ
    obtain ⟨S,hS,R,hR,rfl⟩ := Submodule.mem_sup.mp (heq.le hX)
    rw [add_mul, mul_add, (hR.2 _ hZ).eq, add_sub_add_right_eq_sub]
    exact GradingLie.closed_lie _ _ hS _ hZ
  · rw [←he, ←hc.sample_image A.piece.regular]
    exact ((hc.pull A.piece.regular).sample_eq P.regular P.image_of_whole x).symm

end
end ZilberPink.Coordinates.Dominant

namespace ZilberPink.Coordinates.Dominant
open Set Function HorizontalDimension TopologicalSpace
noncomputable section
variable {A B : ModelObj} {r : ℕ} {V : Variation B.M r} {α : Type*}
  {c : B.X → Submodule ℂ (Mat r) → α} (hc : PathInvariant V c)

include hc in
private theorem PathInvariant.descend {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)
    (hs : Surjective f) (hh : ∀ y, (f ⁻¹' {y}).Finite)
    (ht : (sample (V.pullback hf) (fun x => c (f x)) ''
      optima (weakDefect (B:=A) (V.pullback hf)) (inside univ)).Finite) :
    (sample V c '' optima (weakDefect (B:=B) V) (inside univ)).Finite := by
  have hd := hf.sdim_imageClosure_of_finite_fibers hh
  have he (T) : weakDefect (B:=A) (V.pullback hf) T = weakDefect (B:=B) V (hf.imageClosure T) := by
    rw [weakDefect,weakDefect,V.pullback_restrictedMonodromyRank,hd]
  refine ht.subset ?_
  rintro _ ⟨Y,hy,rfl⟩
  obtain ⟨T,rfl⟩ := hf.surjective_imageClosure hs Y
  refine ⟨T,⟨subset_univ _, fun Z _ hZ => ?_⟩,hc.sample_image hf T⟩
  rw [he,he]
  apply hy.2 _ (subset_univ _)
  refine lt_of_le_of_ne (closure_mono (image_mono hZ.le)) ?_
  intro eq
  have hl := sdim_strictMono A.smooth.1 hZ
  rw [←hd T,←hd Z,eq] at hl
  exact lt_irrefl _ hl

include hc in
private theorem PathInvariant.finite_piece (Y : Subvariety B.X) :
    ∃ P : SmoothPiece B Y, (sample (V.pullback P.regular) (fun x => c (P.val x)) ''
      optima (weakDefect (B:=P.B) (V.pullback P.regular)) (inside univ)).Finite := by
  let P := AnchorSpread.piece B Y
  let U := V.pullback P.regular
  obtain ⟨Q,D,f,hf,hs,_,hh,_,_,hL⟩ := U.exists_finite_open_connectedLevel (B:=P.B) 4
  let R := P.refineOpen Q
  let W := (V.pullback R.regular).pullback hf
  let x := Classical.arbitrary D.X
  have hn : NeatLevel (W.monodromyGroup x) := neatLevel_of_principal (.inr rfl)
    fun e he => ((W.mem_connectedPrincipalGroup D.smooth x 4 e).mp (hL x he)).2.2
  refine ⟨R,(hc.pull R.regular).descend hf hs hh ?_⟩
  exact ((hc.pull R.regular).pull hf).finite_neat hn (whole D.X)

open private HorizontalDimension.lift_weak_optimal from ZilberPink.Geometric.Families in
include hc in
private theorem PathInvariant.finite_on (Y : Subvariety B.X) :
    (sample V c '' optima (weakDefect (B:=B) V) (inside (Y : Set B.X))).Finite := by
  letI := B.M.noetherian
  letI : WellFoundedLT (Subvariety B.X) :=
    StrictMono.wellFoundedLT (f := fun Z : Subvariety B.X => (⟨Z,Z.isClosed⟩ : Closeds B.X))
      (fun _ _ h => h)
  induction Y using (wellFounded_lt (α := Subvariety B.X)).induction with
  | h Y ih =>
    obtain ⟨P,hP⟩ := hc.finite_piece Y
    let D := (Y : Set B.X) ∩ P.Uᶜ
    have hD : IsClosed D := Y.isClosed.inter P.isOpen.isClosed_compl
    have hlt : D ⊂ (Y : Set B.X) := by
      have h := P.range_val.subset (mem_range_self (Classical.arbitrary P.B.X))
      exact lt_of_le_of_ne inter_subset_left fun e => (e.ge h.2).2 h.1
    have hZ (Z : Subvariety B.X) (hz : Z ∈ maximalMembers (inside D)) : Z < Y :=
      (show (Z : Set B.X) ⊆ D from hz.1).trans_lt hlt
    refine (hP.union ((finite_maximalMembers_inside hD).biUnion fun Z hz => ih Z (hZ Z hz))).subset ?_
    rintro _ ⟨W,hw,rfl⟩
    by_cases h : (W : Set B.X) ⊆ D
    · obtain ⟨Z,hz,hle⟩ := exists_maximal_inside hD h
      exact .inr (mem_iUnion₂.mpr ⟨Z,hz,W,optimal_restrict hw hle (hZ Z hz).le,rfl⟩)
    obtain ⟨x,hx,hxD⟩ := not_subset.mp h
    have hu : x ∈ P.U := by_contra fun ht => hxD ⟨hw.1 hx,ht⟩
    obtain ⟨y,rfl⟩ := P.range_val.ge ⟨hu,hw.1 hx⟩
    obtain ⟨T,ht,_⟩ := OrbitLoss.lift_on_piece P hw.1 hx
    exact .inl ⟨T,HorizontalDimension.lift_weak_optimal V P hw ht,ht ▸ hc.sample_image P.regular T⟩

include hc in
/-- Any quantity invariant under integral parallel transport takes only
finitely many values on the restricted monodromies of weak optima. -/
theorem PathInvariant.finite {S : Set B.X} (hS : IsClosed S) :
    (sample V c '' optima (weakDefect (B:=B) V) (inside S)).Finite := by
  letI := B.M.noetherian
  refine ((finite_maximalMembers_inside hS).biUnion fun Z _ => hc.finite_on Z).subset ?_
  rintro _ ⟨W,hw,rfl⟩
  obtain ⟨Z,hz,hle⟩ := exists_maximal_inside hS hw.1
  exact mem_iUnion₂.mpr ⟨Z,hz,W,optimal_restrict hw hle hz.1,rfl⟩

end
end ZilberPink.Coordinates.Dominant

namespace ZilberPink.Coordinates.Dominant
open Set Function HorizontalDimension EndHodge GradingProjector
noncomputable section

variable {A B : ModelObj} {r : ℕ}

def clears (V : Variation B.M r) (x : B.X) (J : Submodule ℂ (Mat r)) : Set ℤ :=
  {d | ∃ P : Projector (form (V.Q x)) (subspace J), FixedSpan.Integral ((d:ℂ) • P.val)}

theorem integral_of_dvd {d b : ℤ} {P : Mat r} (hd : d ∣ b) (hi : FixedSpan.Integral ((d:ℂ) • P)) :
    FixedSpan.Integral ((b:ℂ) • P) := by
  obtain ⟨k,rfl⟩ := hd
  intro i j
  obtain ⟨z,hz⟩ := hi i j
  refine ⟨k*z,?_⟩
  change ((k*z:ℤ):ℂ) = ((d*k:ℤ):ℂ) * P i j
  change (z:ℂ) = (d:ℂ) * P i j at hz
  rw [Int.cast_mul,Int.cast_mul,hz]
  ring

variable (V : Variation B.M r)

theorem clears_invariant : PathInvariant V (clears V) := by
  have go {x y : B.X} (γ : Path (B.M.point x) (B.M.point y)) {J K : Submodule ℂ (Mat r)}
      (h : (V.transportChange γ).act '' (J : Set (Mat r)) = K) : clears V x J ⊆ clears V y K := by
    rintro d ⟨P,hP⟩
    obtain ⟨R,_,hr⟩ := P.exists_marked (V.transportChange_integral γ)
      (V.polarized x x (V.covers x)).nondegenerate (V.polarized y y (V.covers y)).nondegenerate
      (V.transportChange_isometry γ) h
    exact ⟨R,hr d hP⟩
  constructor
  intro x y γ J K h
  refine subset_antisymm (go γ h) (go γ.symm ?_)
  rw [V.transportChange_symm, ←h, image_image]
  change (fun X => (V.transportChange γ).reverse.act ((V.transportChange γ).act X)) '' _ = _
  simp only [RationalChange.reverse_act, image_id']

theorem common_multiple {S : Set (Set ℤ)} (hf : S.Finite) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ T ∈ S, (∃ b ∈ T, b ≠ 0) → ∃ b ∈ T, b ∣ d := by
  classical
  let a : Set ℤ → ℤ := fun T => if h : ∃ b ∈ T, b ≠ 0 then h.choose else 1
  have ha (T) : a T ≠ 0 := by
    unfold a
    split
    · rename_i h
      exact h.choose_spec.2
    · exact one_ne_zero
  refine ⟨∏ T ∈ hf.toFinset, a T, Finset.prod_ne_zero_iff.mpr (fun T _ => ha T), ?_⟩
  intro T hT h
  exact ⟨a T, by rw [show a T = _ from dif_pos h]; exact h.choose_spec.1,
    Finset.dvd_prod_of_mem _ (hf.mem_toFinset.mpr hT)⟩

/-- A single nonzero integer clears the polarized projector onto the
monodromy Lie algebra of every weak optimum in a fixed closed input.
Any smooth model with dense image in the member and any marking may be used. -/
theorem uniform_monodromy_denominator {S : Set B.X} (hS : IsClosed S) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ (A : ModelObj) {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f),
      hf.imageClosure (whole A.X) ∈ optima (weakDefect (B:=B) V) (inside S) →
      ∀ x : A.X, d ∈ clears (V.pullback hf) x (mon (V.pullback hf) x) := by
  have h := clears_invariant (B:=B) V
  obtain ⟨d,hd,hc⟩ := common_multiple (h.finite hS)
  refine ⟨d,hd,fun A f hf ho x => ?_⟩
  let T := clears V (f x) (mon (V.pullback hf) x)
  have ht : ∃ b ∈ T, b ≠ 0 := by
    obtain ⟨P⟩ := mon_projector (D:=A) (V.pullback hf) x
    obtain ⟨b,hb,hi⟩ := P.clears
    exact ⟨b,⟨P,hi⟩,hb⟩
  obtain ⟨b,⟨P,hP⟩,hb⟩ := hc T ⟨_,ho,h.sample_eq hf rfl x⟩ ht
  exact ⟨P,integral_of_dvd hb hP⟩

end
end ZilberPink.Coordinates.Dominant
