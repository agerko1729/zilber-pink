import ZilberPink.HodgeHeight.LinkSpaces

/-!
# Kernel rank and the lifting of a grading certificate

At unchanged orbit increment the generic kernel adds no
directions modulo the point filtration. Strictness of a
graded projection then bounds the rank of the lifted
certificate in terms of the rank allowed on the partner.
-/

namespace ZilberPink.Coordinates.LinkCost

open Set Matrix HodgeSum Dominant
open scoped Topology
noncomputable section
variable {B : ModelObj} {r : ℕ}

private theorem mod_le {D C F : Submodule ℂ (Mat r)} (h : D ≤ C)
    (hr : Filtered.rank F C ≤ Filtered.rank F D) : C ≤ D ⊔ F := by
  have he : D ⊔ F = C ⊔ F := by
    apply Submodule.eq_of_le_of_finrank_le (sup_le_sup_right h F)
    have := Submodule.finrank_sup_add_finrank_inf_eq D F
    have := Submodule.finrank_sup_add_finrank_inf_eq C F
    unfold Filtered.rank at hr
    omega
  rw [he]
  exact le_sup_left

variable {w : ℤ} (U V : WeightedVariation B.M w)
local notation "W" => WeightedVariation.V (U.plus V)
local notation "L" => MTQuotient.l (projRight U.r V.r)

/-- The generic Lie algebra can be taken on any smooth dense
piece, even if the given point is singular on the member. -/
theorem kernel_mod {Z : Subvariety B.X} (S : SmoothPiece B Z) {x : B.X} (hx : x ∈ (Z : Set B.X))
    (he : (W).pointOrbitRank x - V.V.pointOrbitRank x = (W).data.a Z - V.V.data.a Z) :
    ∃ t : S.B.X, ∃ hy : S.val t ∈ (W).patch x, (W).pointOrbitRank (S.val t) = (W).data.a Z ∧
      (W).pointLieSpace x ≤ (W).chartLieSpace hy ∧
      (W).chartLieSpace hy ⊓ (L).ker ≤ (W).pointLieSpace x ⊔ parabolicSpace (W).label ((W).H x x) := by
  let T := (U.plus V).V
  let P := (projRight U.r V.r).l
  let F := parabolicSpace T.label (T.H x x)
  have hn : B.M.Near x (T.ChartProjection V.V x x P) := by
    apply (T.openPatch x x (T.covers x)).mono
    intro t ht
    have h : T.ChartQuotient V.V x x (projRight U.r V.r) t :=
      ⟨ht,ht.2,U.V.directSum_compatible_right V.V (U.weight.trans V.weight.symm) ht⟩
    exact h.projection (U.weight.trans V.weight.symm)
  obtain ⟨E,hE,hnE,hreg⟩ := B.M.generic_immersedPlot Z
  have hS : ¬ (Z : Set B.X) ⊆ S.Uᶜ := by
    obtain ⟨z,hS,hz⟩ := S.nonempty
    exact fun h => h hz hS
  have hbad : ¬ (Z : Set B.X) ⊆ E ∪ S.Uᶜ := fun h =>
    (isPreirreducible_iff_isClosed_union_isClosed.mp Z.isIrreducible.2 E S.Uᶜ hE S.isOpen.isClosed_compl h).elim hnE hS
  obtain ⟨y,⟨hyZ,hyE⟩,hy,hgy,hay,_,hsub,_,hcl⟩ := T.regular_control_max B.smooth hx (T.covers x)
    (hE.union S.isOpen.isClosed_compl) hbad (fun z hz ht => hreg z hz (fun hh => ht (Or.inl hh)))
  obtain ⟨t,rfl⟩ := S.range_val.ge ⟨not_not.mp (fun h => hyE (Or.inr h)),hyZ⟩
  let C := T.chartLieSpace hy
  let K := C ⊓ P.ker
  let D := T.pointLieSpace x
  have hd : D ≤ C := lieSpace_mono (T.markedGroup_rational (T.covers x)) (T.markedGroup_rational hy) hsub
  refine ⟨t,hy,hay,hd,?_⟩
  have hP := hn.and (T.near_filtered_rank_ge B.smooth (T.covers x) K)
  have hnear := (B.M.eventually_point_iff x (fun u => B.M.Near (B.M.value u) _)).mpr hP.near
  obtain ⟨u,hu,hpu⟩ := ((mem_closure_iff_frequently.mp hcl).and_eventually hnear).exists
  obtain ⟨z,hz,⟨⟨hp,hr⟩,hh⟩,hgz,ha⟩ := T.exists_maxima_near B.smooth hu.1 (hpu.and hu.2.2)
  obtain ⟨hzi,hzle⟩ := hh hz
  have hcz : T.chartLieSpace hzi = C := Submodule.eq_of_le_of_finrank_eq
    (lieSpace_mono (T.markedGroup_rational hzi) (T.markedGroup_rational hy) hzle)
    ((T.chart_finrank hzi).symm.trans (hgz.trans (hgy.symm.trans (T.chart_finrank hy))))
  have hb : V.V.pointOrbitRank z = V.V.data.a Z := (MovingField.right U V).max_of_max B.smooth hz ha
  have ht : Filtered.rank F K ≤ Filtered.rank F (D ⊓ P.ker) := calc
    _ ≤ Filtered.rank (parabolicSpace T.label (T.H x z)) K := hr
    _ = T.pointOrbitRank z - V.V.pointOrbitRank z := by rw [hp.increment hzi,hcz];rfl
    _ = T.pointOrbitRank x - V.V.pointOrbitRank x := by rw [ha,hb];exact he.symm
    _ = _ := hn.self.increment (T.covers x)
  exact (mod_le (inf_le_inf_right _ hd) ht).trans (sup_le_sup_right inf_le_left F)

end
end ZilberPink.Coordinates.LinkCost

/-! ## Transporting the normalizer constraint to a special fiber -/

namespace ZilberPink.Coordinates.LinkCost

open Matrix Set EndHodge GradingProjector HodgeSum Dominant RationalAdvance
noncomputable section
variable {r : ℕ}

private theorem image_lie (e : RationalChange r) {G K : Set (Mat r)}
    (hg : RationalGroup G) (hk : RationalGroup K) (h : e.act '' G = K) :
    e.act '' (lieSpace hg : Set (Mat r)) = (lieSpace hk : Set (Mat r)) := by
  have hr : MapsTo e.reverse.act K G := by
    rw [← h]
    rintro _ ⟨T,hT,rfl⟩
    rwa [e.reverse_act]
  refine subset_antisymm (image_subset_iff.mpr (e.maps_lie (image_subset_iff.mp h.le))) ?_
  exact fun T hT => ⟨_,e.reverse.maps_lie hr hT,e.act_reverse T⟩

variable {B : ModelObj} {w : ℤ} (U V : WeightedVariation B.M w) {x y : B.X}
local notation "J" => Variation.directSum U.V V.V (U.weight.trans V.weight.symm)
local notation "R" => MTQuotient.l (projRight U.r V.r)
local notation "P" => parabolicSpace (Variation.label J) (Variation.H J x x)

private theorem transition_axis (hy : y ∈ (J).patch x) (A : Mat U.r) :
    ∃ T, ((J).transition hy ((J).covers y)).act (block T 0) = block A (0 : Mat V.r) := by
  let e := (J).transition hy ((J).covers y)
  have he : ∃ T, block T (0 : Mat V.r) = e.reverse.act (block A 0) := by
    change ∃ T, block T (0 : Mat V.r) =
      (block (U.V.change y x y) (V.V.change y x y)).map (Int.castRingHom ℂ) * block A 0 *
        (block (U.V.change x y y) (V.V.change x y y)).map (Int.castRingHom ℂ)
    simp only [block_map,block_mul,mul_zero,zero_mul]
    exact ⟨_,rfl⟩
  obtain ⟨T,he⟩ := he
  exact ⟨T,(congrArg e.act he).trans (e.act_reverse _)⟩

theorem marked_constraints (hy : y ∈ (J).patch x)
    (hd : (J).pointLieSpace x ≤ (J).chartLieSpace hy)
    (hk : (J).chartLieSpace hy ⊓ (R).ker ≤ (J).pointLieSpace x ⊔ P)
    {G : Set (Mat (U.r+V.r))} (hG : RationalGroup G)
    (hl : (J).pointLieSpace y ≤ lieSpace hG)
    (hbr : ∀ A : Mat U.r, block A 0 ∈ lieSpace hG → ∀ T ∈ (J).pointLieSpace y,
      T*block A 0-block A 0*T ∈ (J).pointLieSpace y)
    {d : ℤ} (hn : d ≠ 0) (hcl : d ∈ clears (B := B) (J) y (lieSpace hG))
    {N : ℕ} (hN : d.natAbs ≤ N) :
    ∃ L : Submodule ℂ (Mat (U.r+V.r)), BoundedLie (J).weight (J).label ((J).Q x) ((J).H x x) L N ∧
      L ⊓ rightSpace U V x ≤ (J).pointLieSpace x ⊔ P := by
  let e := (J).transition hy ((J).covers y)
  let hL := e.reverse.rational_preimage hG
  let C := (J).chartLieSpace hy
  let L := lieSpace hL
  have hC : e.act '' ((J).pointLieSpace y : Set (Mat (U.r+V.r))) = C :=
    image_lie e _ _ (e.pointGroup_eq ((J).compatibility _ _ _ hy ((J).covers y)))
  have hL' : e.act '' (lieSpace hG : Set (Mat (U.r+V.r))) = L := by
    apply image_lie e hG hL
    refine subset_antisymm ?_ (fun T ht => ⟨_,ht,e.act_reverse T⟩)
    rintro _ ⟨T,ht,rfl⟩
    change e.reverse.act (e.act T) ∈ G
    rwa [e.reverse_act]
  have hle : C ≤ L := fun _ hx => hL'.le (image_mono hl (hC.ge hx))
  obtain ⟨Q,hQ⟩ := hcl
  obtain ⟨S,_,hs⟩ := Q.exists_marked ((J).transition_integral _ _)
    ((J).polarized y y ((J).covers y)).nondegenerate ((J).polarized x y hy).nondegenerate
    ((J).isometry _ _ _ hy ((J).covers y)) hL'
  refine ⟨L, ⟨GradingLie.rational_lie hL, GradingLie.closed_lie hL,
    hle (hd (grade_mem_lie _ _ _ ((J).polarized x x ((J).covers x)).basis)), S,d,hn,hN,hs _ hQ⟩, ?_⟩
  apply intersection_le U V x hd hle (GradingLie.closed_lie ((J).markedGroup_rational hy)) hk
  intro A hA T hT
  obtain ⟨X,hX,rfl⟩ := hC.ge hT
  obtain ⟨D,he⟩ := transition_axis U V hy A
  have hD : block D 0 ∈ lieSpace hG := by
    obtain ⟨Y,hY,hY'⟩ := hL'.ge hA
    have heq := congrArg e.reverse.act (hY'.trans he.symm)
    change e.reverse.act (e.act Y) = e.reverse.act (e.act (block D 0)) at heq
    rw [e.reverse_act,e.reverse_act] at heq
    exact heq ▸ hY
  change e.act (block D 0) = block A 0 at he
  rw [← he,← act_bracket]
  exact hC.le ⟨_,hbr D hD X hX,rfl⟩

end
end ZilberPink.Coordinates.LinkCost

/-! ## Filtered rank after lifting a grading certificate -/

namespace ZilberPink.Coordinates.LinkCost
open Set Matrix EndHodge GradingProjector HodgeSum Dominant RationalAdvance TripleCut
open private MTQuotient.exists_cutoff MTQuotient.keep MTQuotient.keep_spec from ZilberPink.MTFiltration
noncomputable section

private theorem strict {r s : ℕ} {w : ℤ} {a : Fin r → ℤ} {B : Mat r} {b : Fin s → ℤ} {C : Mat s}
    {P : MTQuotient r s} (h : P.Compatible w a B b C) (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    {K : Submodule ℂ (Mat r)} (hK : RationalSpace K) (hc : GradingLie.Closed K) (hg : grade w a B ∈ K)
    (hr : ∀ X ∈ K, P.Respects X) :
    Filtered.Strict P.l (parabolicSpace a B) (parabolicSpace b C) K := by
  obtain ⟨l,z,d,hz,ha,hb⟩ := MTQuotient.exists_cutoff a b 0
  have he (T : Mat r) (ht : T ∈ K) :
      P.l (MTQuotient.keep z d w a B T) = MTQuotient.keep z d w b C (P.l T) := by
    simp only [MTQuotient.keep,map_sub,map_sum,map_smul,h.l_adjointAction (hr T ht) (hz _)]
  have hm (T : Mat r) (ht : T ∈ K) : MTQuotient.keep z d w a B T ∈ K := by
    refine K.sub_mem ht (K.sum_mem fun i _ => K.smul_mem _ ?_)
    have hn := GradingLie.point_normalizes hB hK hc hg
      (torus_le_pointGroup w a B (torusOperator_mem w a B hB (hz i)))
    change torusOperator w a B (z i) * T * torusOperator w a B (z i)⁻¹ ∈ K
    rw [←torusOperator_inverse w a hB (hz i)]
    exact hn.2 T ht
  have ha' := MTQuotient.keep_spec hz ha hB w
  have hb' := MTQuotient.keep_spec hz hb hC w
  rw [endFiltration_zero] at ha' hb'
  apply le_antisymm
  · rintro _ ⟨T,⟨ht,hf⟩,rfl⟩
    refine ⟨⟨T,ht,rfl⟩,?_⟩
    rw [←(ha' T).2 hf,he T ht]
    exact (hb' _).1
  rintro _ ⟨⟨T,ht,rfl⟩,hf⟩
  exact ⟨_,⟨hm T ht,(ha' T).1⟩,(he T ht).trans ((hb' _).2 hf)⟩

variable {B : ModelObj} {w : ℤ} (U V : WeightedVariation B.M w) (x : B.X)
local notation "J" => Variation.directSum U.V V.V (U.weight.trans V.weight.symm)
local notation "R" => MTQuotient.l (projRight U.r V.r)
local notation "D" => Variation.pointLieSpace J x
local notation "F" => parabolicSpace (Variation.label J) (Variation.H J x x)
local notation "G" => parabolicSpace V.V.label (V.V.H x x)

private theorem lift_rank {L K : Submodule ℂ (Mat (U.r+V.r))} {S : Submodule ℂ (Mat V.r)}
    (hL : L ⊓ rightSpace U V x ≤ D ⊔ F) (hK : K ≤ L ⊓ lifted U V S)
    (hr : RationalSpace K) (hc : GradingLie.Closed K) (hg : GradingLie.fiber (J) x ∈ K) :
    Filtered.rank F K ≤ (J).pointOrbitRank x - V.V.pointOrbitRank x + Filtered.rank G S := by
  have hst := strict (U.V.directSum_compatible_right V.V (U.weight.trans V.weight.symm) ((J).covers x))
    ((J).polarized x x ((J).covers x)).basis (V.V.polarized x x (V.V.covers x)).basis hr hc hg (by
      intro X hX
      obtain ⟨⟨A,T⟩,_,rfl⟩ := (hK hX).2
      change (projRight U.r V.r).q * block A T = second (block A T) * (projRight U.r V.r).q
      rw [second_block,project_right])
  have hi : K.map R ≤ S := by
    rintro _ ⟨X,hX,rfl⟩
    obtain ⟨⟨A,T⟩,⟨_,ht⟩,rfl⟩ := (hK hX).2
    change second (block A T) ∈ S
    rwa [second_block]
  have hk : K ⊓ (R).ker ≤ (D ⊓ (G).comap R) ⊔ F := by
    rintro X ⟨hX,hz⟩
    obtain ⟨⟨A,T⟩,_,he⟩ := (hK hX).2
    change block A T = X at he
    have ht : T = 0 := (second_block A T).symm.trans ((congrArg second he).trans hz)
    subst T
    have hl : X ∈ rightSpace U V x := ⟨(A,0),⟨Submodule.mem_top,(V.V.pointLieSpace x).zero_mem⟩,he⟩
    obtain ⟨Y,hy,Z,hf,he'⟩ := Submodule.mem_sup.mp (hL ⟨(hK hX).1,hl⟩)
    refine Submodule.mem_sup.mpr ⟨Y,⟨hy,?_⟩,Z,hf,he'⟩
    have hy' := U.V.directSum_lie_block V.V (U.weight.trans V.weight.symm) x hy
    have hh : Z = X - Y := by rw [←he',add_sub_cancel_left]
    rw [hh,←he,hy',block_sub,zero_sub] at hf
    change R Y ∈ G
    exact (Submodule.neg_mem_iff _).mp ((block_mem_parabolic _ _ _ _ _ _).mp hf).2
  let H := D ⊓ (G).comap R
  have hf : Filtered.rank F (K ⊓ (R).ker) ≤ Filtered.rank F H := by
    apply (Filtered.rank_mono _ hk).trans
    have he : Filtered.rank F F = 0 := by rw [Filtered.rank,inf_idem,sub_self]
    exact (Filtered.rank_sup_le F H F).trans_eq (by rw [he,add_zero])
  obtain ⟨_,_,hd,hs⟩ := (PairGain.right_chart U V x).projection (U.weight.trans V.weight.symm)
  have hp : D ⊓ F ≤ (G).comap R := fun _ h => (hs.le (Submodule.mem_map_of_mem h)).2
  have hj := Filtered.rank_sub_map_of_preserves hp
  change (D).map R = V.V.pointLieSpace x at hd
  rw [hd] at hj
  change (J).pointOrbitRank x - V.V.pointOrbitRank x = Filtered.rank F H at hj
  have hh : Filtered.rank F K - Filtered.rank G (K.map R) = Filtered.rank F (K ⊓ (R).ker) :=
    hst.rank_sub_image
  exact (sub_le_iff_le_add.mp (hh.le.trans (hf.trans_eq hj.symm))).trans
    (add_le_add_right (Filtered.rank_mono _ hi) _)

/-- Any certificate on the partner admits a lift with a polynomial
denominator. The rank bound increases by the point orbit increment. -/
theorem lift_cert :
    ∃ C e : ℕ, ∀ (x : B.X) (N : ℕ), 1 ≤ N → ∀ L : Submodule ℂ (Mat (U.r+V.r)),
      BoundedLie (J).weight (J).label ((J).Q x) ((J).H x x) L N →
      L ⊓ rightSpace U V x ≤ (J).pointLieSpace x ⊔ parabolicSpace (J).label ((J).H x x) →
      ∀ s : ℤ, Cert V.V x N s → Cert (J) x (C*N^e) (s + (J).pointOrbitRank x - V.V.pointOrbitRank x) := by
  obtain ⟨C,e,hC⟩ := boundedLie_inf (U.r+V.r) 2
  refine ⟨C,e,fun x N hn L hl h s hs => ?_⟩
  obtain ⟨S,P,hr,hc,hg,ha,hd⟩ := hs
  let T : Fin 2 → Submodule ℂ (Mat (U.r+V.r)) := ![L,lifted U V S]
  have ht : ∀ i, BoundedLie (J).weight (J).label ((J).Q x) ((J).H x x) (T i) N := by
    intro i
    fin_cases i
    · exact hl
    exact bounded_lift U V x ⟨hr,hc,hg,P,hd⟩
  obtain ⟨hr',hc',hg',Q,hq⟩ := hC ((J).polarized x x ((J).covers x)) T N hn ht
  refine ⟨⨅ i,T i,Q,hr',hc',hg',?_,hq⟩
  have h' := lift_rank U V x (S := S) h (le_inf (iInf_le T 0) (iInf_le T 1)) hr' hc' hg'
  exact h'.trans (by omega)

end
end ZilberPink.Coordinates.LinkCost
