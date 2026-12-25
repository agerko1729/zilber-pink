import ZilberPink.ModelConjugation.Ideals
import ZilberPink.ModelConjugation.Stationary
import ZilberPink.RationalCurves.Ideals
import ZilberPink.RestrictedLevelDomain
import ZilberPink.SpinDimensionIndex
import ZilberPink.SurjectiveDominating

/-!
# Restricting ambient ideals along a regular map

When the restricted loops lie in the generic group, each ambient
rational ideal gives a based adjoint subsystem. Its generic orbit
rank is bounded by the filtered rank of the ambient ideal, even
when restriction decreases monodromy.
-/

namespace ZilberPink.Coordinates.ModelConjugation
open Set EndHodge Matrix WeightedVariation
open private rational_right_inverse Variation.Subsystem.columns from ZilberPink.RationalCurves.Ideals
noncomputable section
variable {A B : ModelObj} {r s : ℕ}

private theorem ad_preserves {V : Variation B.M r} {x : B.X} {J : Submodule ℂ (Mat r)}
    {E : IntegralEmbedding (r*r) s} (D : (V.based B.smooth x).endomorphisms.Subsystem E)
    (he : E.space = subspace J) (hj : ∀ X ∈ J, ∀ T ∈ J, X*T - T*X ∈ J) :
    J ⊓ parabolicSpace V.label (V.H x x) ≤ (parabolicSpace D.label (D.H x x)).comap E.ad := by
  have hb := (V.polarized x x (V.covers x)).basis
  have hx := (V.based B.smooth x).covers x
  have hc := D.basis x x hx
  have hw : WeightZeroMap E.A D.label (D.H x x) (label V.label) (action (V.H x x)) := by
    have h := D.compatible x x hx
    change WeightZeroMap _ _ _ _ (action ((V.based B.smooth x).H x x)) at h
    rwa [Variation.based_H,Variation.referenceTransport_self,RationalChange.one_l,one_mul] at h
  have hd : WeightZeroMap E.bracketMatrix D.label (D.H x x) (label D.label) (action (D.H x x)) := by
    intro z hz
    rw [←action_torusOperator 0 _ hc hz]
    exact IntegralEmbedding.bracketMatrix_intertwine he hj
      (torus_invertible _ _ _ hb (torusOperator_mem V.weight _ _ hb hz))
      (torus_invertible _ _ _ hc (torusOperator_mem _ _ _ hc hz))
      (by rw [action_torusOperator V.weight _ hb hz]; exact hw z hz)
  rintro T ⟨hT,hp⟩
  obtain ⟨v,rfl⟩ := (IntegralEmbedding.basisMap_range he).ge hT
  have h := hw.injective_step_iff hc (action_det_ne hb) E.injective 0 v
  rw [step_iff hb,endFiltration_zero] at h
  have hu := hd.maps_step hc (action_det_ne hc) 0 (h.mp hp)
  rw [step_iff hc,endFiltration_zero,E.bracketMatrix_mulVec,unpack_pack] at hu
  exact hu

variable {V : Variation B.M r} {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f) (x : A.X)

theorem SmallIdeal.subsystem {J : Submodule ℂ (Mat r)} (h : SmallIdeal (B := B) V (f x) J)
    (hg : (V.pullback hf).algebraicMonodromy x ⊆ (V.pullback hf).genericGroup x) :
    ∃ (s : ℕ) (E : IntegralEmbedding (r*r) s)
      (D : ((V.pullback hf).based A.smooth x).endomorphisms.Subsystem E),
      E.space = subspace J ∧ D.variation.data.a (whole A.X) ≤ 1 := by
  let W := V.pullback hf
  have hu := V.pullback_genericGroup_le hf x
  have hn := hu.trans h.normalizes
  obtain ⟨s,E,he,⟨D⟩⟩ := (W.exists_matrixSubsystem_iff A.smooth x J).mpr ⟨h.rational,hn,hg.trans hn⟩
  refine ⟨s,E,D,he,?_⟩
  have hm : lieSpace (D.variation.rational_genericGroup A.smooth x) ≤ J.map E.ad := by
    rw [←D.based_map_generic_lie he]
    rintro _ ⟨X,hX,rfl⟩
    obtain ⟨M⟩ := V.exists_monodromySplit_smooth B.smooth (f x)
    obtain ⟨Y,hY,hc⟩ := M.actions_eq X (lieSpace_mono (W.rational_genericGroup A.smooth x)
      (V.rational_genericGroup B.smooth (f x)) hu hX)
    obtain ⟨Z,hZ,hb⟩ := V.ideal_split (f x) h.sub h.bracket hY
    have h₁ := IntegralEmbedding.ad_eq_zero_of_commute he (fun T ht => hc T (h.sub ht))
    have h₂ := IntegralEmbedding.ad_eq_zero_of_commute he (fun T ht => (hb T ht).symm)
    rw [map_sub,sub_eq_zero] at h₁ h₂
    exact ⟨Z,hZ,(h₁.trans h₂).symm⟩
  let F := parabolicSpace W.label (W.H x x)
  let G := parabolicSpace D.label (D.H x x)
  have hp := ad_preserves (B := A) D he (fun X hX => h.bracket X (h.sub hX))
  have hh : Filtered.rank G (J.map E.ad) ≤ Filtered.rank F J := sub_nonneg.mp
    ((Filtered.rank_sub_map_of_preserves hp).symm ▸ Filtered.rank_nonneg F (J ⊓ G.comap E.ad))
  rw [D.variation.domain_eq_generic_rank x]
  exact (Filtered.rank_mono G hm).trans (hh.trans h.rank_le)

/-- A restricted adjoint can be smaller than the sum of the ambient
ideals. Project their spanning columns onto the restricted subsystem. -/
theorem quotient_of_covered {W : Variation A.M r} {E : IntegralEmbedding r s} (D : W.Subsystem E)
    {n : ℕ} {d : Fin n → ℕ} {F : ∀ i, IntegralEmbedding r (d i)} (T : ∀ i, W.Subsystem (F i))
    (h : E.space ≤ ⨆ i, (F i).space) :
    (sum (Finset.univ.toList.map (fun i => (T i).weighted))).V.LocalHodgeQuotient D.variation := by
  let U := sum (Finset.univ.toList.map (fun i => (T i).weighted))
  obtain ⟨⟨M,hr,hw⟩,hH⟩ := Variation.Subsystem.columns (S := A) T Finset.univ.toList
  have hi : E.space ≤ M.mulVecLin.range := h.trans (iSup_le fun i => hH i (by simp))
  refine ⟨U.weight,fun x => ?_⟩
  obtain ⟨P,hP,ht⟩ := D.projection x
  have hs : (P.q * M).mulVecLin.range = ⊤ := eq_top_iff.mpr (by
    intro v _
    obtain ⟨u,hu⟩ := hi (E.mem_space v)
    refine ⟨u,?_⟩
    change M.mulVec u = E.A.mulVec v at hu
    change (P.q * M).mulVec u = v
    rw [←mulVec_mulVec,hu,←hP,mulVec_mulVec,P.right_inv,one_mulVec])
  obtain ⟨Q,hQ⟩ := rational_right_inverse _ (by intro σ; rw [Matrix.map_mul,P.rational_q,hr]) hs
  refine ⟨x,x,Q,((U.V.openPatch x x (U.V.covers x)).and (W.openPatch x x (W.covers x))).mono fun y hy => ?_⟩
  refine ⟨hy.1,hy.2,?_⟩
  change Q.Compatible U.V.weight U.V.label (U.V.H x y) D.label (D.H x y)
  rw [U.weight,MTQuotient.Compatible,hQ]
  intro z hz
  rw [Matrix.mul_assoc,hw x y hy.1 hy.2 z hz,←Matrix.mul_assoc,ht y hy.2 z hz,Matrix.mul_assoc]

end
end ZilberPink.Coordinates.ModelConjugation

/-!
## Filling adjoint subsystems and an unrestricted fixed part

A family of adjoint subsystems need only cover the monodromy
algebra. Each subsystem with varying periods may be pulled back
from its own filling base. The comparison of ranks survives
forming simultaneous sums.
-/

namespace ZilberPink.Coordinates.ModelConjugation
open Set EndHodge WeightedVariation
open private empty_point_rank from ZilberPink.AAJRank
noncomputable section
variable {B : ModelObj} {r : ℕ} {w : ℤ} {V : Variation B.M r}

/-- The sum of these weight-zero representations detects all point
orbit dimensions of the original variation. -/
def RegularFactors (V : Variation B.M r) : Prop :=
  ∃ L : List (WeightedVariation B.M 0),
    (∀ U ∈ L, U.V.data.p (whole B.X) ≠ 0 → RegularSource (B := B) U) ∧
    V.LocalHodgeRepresentation (sum L).V ∧ ∀ x, V.pointOrbitRank x = (sum L).V.pointOrbitRank x

theorem RegularFactors.invariant (h : RegularFactors (B := B) V) : DomainInvariant (B := B) V := by
  obtain ⟨L,hL,_,he⟩ := h
  have ht : V.data.a = (sum L).V.data.a := funext fun Y =>
    (Variation.orbit_shift_of_points (fun x => sub_eq_zero.mpr (he x)) Y).trans (add_zero _)
  change Invariant (B := B) V.data.a
  rw [ht]
  exact invariant_source_sum L hL

theorem RegularFactors.pullback (h : RegularFactors (B := B) V) {A : ModelObj} {f : A.X → B.X}
    (hf : A.M.RegularInCharts B.M f) : RegularFactors (B := A) (V.pullback hf) := by
  obtain ⟨L,hL,hp,he⟩ := h
  refine ⟨L.map (WeightedVariation.pullback hf),?_,?_⟩
  · intro T hT hn
    obtain ⟨U,hU,rfl⟩ := List.mem_map.mp hT
    refine (hL U hU ?_).pullback hf
    intro hz
    apply hn
    change (U.V.pullback hf).data.p (whole A.X) = 0
    rw [U.V.pullback_period hf B.smooth _]
    exact le_antisymm ((U.V.period_mono (le_whole _)).trans_eq hz) (Int.natCast_nonneg _)
  rw [←pullback_sum hf]
  exact ⟨hp.pullback hf,fun x => he (f x)⟩

theorem regularFactors_sum (L : List (WeightedVariation B.M w))
    (h : ∀ U ∈ L, RegularFactors (B := B) U.V) : RegularFactors (B := B) (sum L).V := by
  induction L with
  | nil =>
    exact ⟨[],by simp,representation_empty _ _,fun x => (empty_point_rank x).trans (empty_point_rank x).symm⟩
  | cons U L ih =>
    obtain ⟨P,hP,hp,he⟩ := h U (List.mem_cons_self ..)
    obtain ⟨Q,hQ,hq,hf⟩ := ih fun T ht => h T (List.mem_cons_of_mem _ ht)
    refine ⟨P ++ Q,fun T ht => (List.mem_append.mp ht).elim (hP T) (hQ T),?_⟩
    rw [sum_append]
    exact ⟨representation_plus hp hq,fun x => point_rank_plus_of_representation hp hq x (he x) (hf x)⟩

/-- The moving adjoint is covered by the given subsystems. They
need not be disjoint, and the fixed adjoint is unrestricted. -/
theorem RegularFactors.of_adjoint (V : Variation B.M r) (x : B.X) {n : ℕ} {d : Fin n → ℕ}
    {E : ∀ i, IntegralEmbedding (r*r) (d i)}
    (T : ∀ i, (V.based B.smooth x).endomorphisms.Subsystem (E i))
    (hm : subspace (lieSpace (V.rational_algebraicMonodromy x)) ≤ ⨆ i, (E i).space)
    (ht : ∀ i, (T i).variation.data.p (whole B.X) ≠ 0 → RegularSource (B := B) (T i).weighted) :
    RegularFactors (B := B) V := by
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth B.smooth x
  let L := Finset.univ.toList.map (fun i => (T i).weighted)
  let C := D.fixed.weighted
  have hq : (sum L).V.LocalHodgeRepresentation D.moving.variation :=
    (quotient_of_covered (A := B) D.moving T (D.monodromy.le.trans hm)).representation
  have hp : V.LocalHodgeRepresentation (sum L).V := by
    apply representation_sum
    intro U hU
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hU
    exact V.endSubsystem_representation B.smooth x (T i)
  have hx : V.LocalHodgeRepresentation ((sum L).plus C).V :=
    representation_pair hp (V.endSubsystem_representation B.smooth x D.fixed)
  have hy : ((sum L).plus C).V.LocalHodgeRepresentation D.joint.V :=
    representation_plus hq (.refl _)
  refine ⟨L ++ [C],?_,?_⟩
  · intro U hU hn
    rcases List.mem_append.mp hU with hU | hU
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hU
      exact ht i hn
    rw [List.mem_singleton.mp hU] at hn
    exact (hn D.zero).elim
  rw [sum_append,sum_singleton]
  refine ⟨hx,fun y => ?_⟩
  rw [←Variation.domain_point,←Variation.domain_point]
  exact le_antisymm ((D.orbit _).symm.trans_le (hy.orbit_le _)) (hx.orbit_le _)

/-- If the period map fills the monodromy orbit, the fixed part
cannot obstruct conjugation invariance. -/
theorem RegularFactors.of_moving (V : Variation B.M r) (z : B.X)
    (h : V.data.p (whole B.X) ≠ 0 → V.monodromyOrbitRank z ≤ V.data.p (whole B.X)) :
    RegularFactors (B := B) V := by
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth B.smooth z
  refine RegularFactors.of_adjoint V z (fun _ : Fin 1 => D.moving) ?_ (fun _ hp => ?_)
  · rw [iSup_const,D.monodromy]
    exact le_rfl
  apply RegularSource.self
  change D.moving.variation.data.a (whole B.X) ≤ D.moving.variation.data.p (whole B.X)
  rw [D.moving_period] at hp ⊢
  exact (D.orbitRank_at z).symm.trans_le (h hp)

theorem invariant_monodromy_sum (L : List (WeightedVariation B.M w)) (z : B.X)
    (h : ∀ U ∈ L, U.V.monodromyOrbitRank z ≤ 1) : DomainInvariant (B := B) (sum L).V := by
  apply RegularFactors.invariant
  refine regularFactors_sum L fun U hU => RegularFactors.of_moving U.V z fun hp => ?_
  have h₁ := h U hU
  have h₂ : 0 ≤ U.V.data.p (whole B.X) := Int.natCast_nonneg _
  omega

theorem invariant_small_monodromy (V : Variation B.M r) (z : B.X) (h : V.monodromyOrbitRank z ≤ 1) :
    DomainInvariant (B := B) V := by
  have hu := invariant_monodromy_sum [V.asWeighted] z (by simpa using h)
  rwa [sum_singleton] at hu

end
end ZilberPink.Coordinates.ModelConjugation

/-!
## A common field for small rational monodromy ideals

A level cover of each smooth piece allows the restricted variation
to use the ambient ideals individually. Their sum sees all the
restricted monodromy. Adjoining the entire restricted fixed part
recovers the original domain ranks. Noetherian induction includes
the closed sets missed by the dominant level maps.
-/

namespace ZilberPink.Coordinates.ModelConjugation
open Set EndHodge WeightedVariation
noncomputable section
variable {A B : ModelObj} {r : ℕ} {V : Variation B.M r} {z : B.X} {f : A.X → B.X}

private theorem invariant_level (h : SmallIdeals (B := B) V z)
    (hf : A.M.RegularInCharts B.M f) (x : A.X)
    (hg : (V.pullback hf).algebraicMonodromy x ⊆ (V.pullback hf).genericGroup x) :
    DomainInvariant (B := A) (V.pullback hf) := by
  classical
  let W := V.pullback hf
  obtain ⟨n,J,hJ,he⟩ := h.at_point (f x)
  choose d E T he' ha using fun i => (hJ i).subsystem hf x hg
  have hm : subspace (lieSpace (W.rational_algebraicMonodromy x)) ≤ ⨆ i, (E i).space := by
    simp only [he']
    have ht (K : Submodule ℂ (Mat r)) : subspace K = K.map (unpackEquiv r).symm.toLinearMap :=
      Submodule.comap_equiv_eq_map_symm _ _
    simp only [ht,←Submodule.map_iSup,he]
    exact Submodule.map_mono (V.lie_monodromy_pullback_le hf x)
  apply RegularFactors.invariant
  refine RegularFactors.of_adjoint W x T hm fun i hp => ?_
  exact RegularSource.small (T i).weighted (ha i) (lt_of_le_of_ne (Int.natCast_nonneg _) hp.symm)

theorem DomainInvariant.of_surjective (hf : A.M.RegularInCharts B.M f) (hs : Function.Surjective f)
    (h : DomainInvariant (B := A) (V.pullback hf)) : DomainInvariant (B := B) V := by
  obtain ⟨S,hS⟩ := h
  obtain ⟨R,hR⟩ := parameters_action A
  obtain ⟨T,hT⟩ := parameters_map A B hf
  refine domainInvariant_of_points ⟨S ∪ R ∪ T,fun σ hσ C x => ?_⟩
  obtain ⟨D⟩ := hR σ (fun c hc => hσ c (by simp [hc]))
  obtain ⟨y,rfl⟩ := hs x
  have he := hS σ (fun c hc => hσ c (by simp [hc])) D (point y)
  rw [D.point,Variation.domain_point,Variation.domain_point] at he
  rw [←hT σ (hσ.mono Finset.subset_union_right) D C y]
  exact he.le

/-- The ideals may be permuted by loops. Their filtered ranks are
tested in a single marking, and the fixed part is unrestricted. -/
theorem SmallIdeals.invariant (h : SmallIdeals (B := B) V z) : DomainInvariant (B := B) V := by
  refine invariant_of_pieces V.data.a fun Y => ?_
  obtain ⟨P⟩ := B.exists_smoothPiece Y
  obtain ⟨C,g,hg,hd,hp⟩ := (V.pullback P.regular).exists_principal_dominant P.B.smooth 3
  let k := P.regular.comp hg
  let W := V.pullback k
  let x := Classical.arbitrary C.X
  have ht : W.algebraicMonodromy x ⊆ W.genericGroup x := by
    apply matrixClosure_le _ (W.rational_genericGroup C.smooth x)
    intro e he
    exact W.principal_monodromy C.smooth he (Or.inl rfl) (hp x e he)
  have hh := invariant_level h k x ht
  obtain ⟨R⟩ := hg.exists_multisection hd
  let Q := P.refineOpen R.piece
  have he : W.pullback R.regular = (V.pullback Q.regular).pullback R.map := rfl
  have hr := hh.pullback R.regular
  change DomainInvariant (B := R.C) (W.pullback R.regular) at hr
  rw [he] at hr
  refine ⟨Q,?_⟩
  have ha : (V.pullback Q.regular).data.a = V.data.a ∘ Q.regular.imageClosure :=
    funext fun Z => (V.pullback_ranks Q.regular B.smooth Z).2
  rw [←ha]
  exact DomainInvariant.of_surjective R.map R.onto_finite.1 hr

/-- This includes a nontrivial fixed part and arbitrary base loops. -/
theorem invariant_ternary (h : SpinProduct.HasTernaryIdeals (B := B) V) : DomainInvariant (B := B) V := by
  obtain ⟨x,D,hD⟩ := h
  exact (SmallIdeals.of_ternary (B := B) D hD).invariant

end
end ZilberPink.Coordinates.ModelConjugation
