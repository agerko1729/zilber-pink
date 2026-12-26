import ZilberPink.LegendreReciprocalLoops
import ZilberPink.Monodromy.Transvections
import ZilberPink.MovingPeriods.Lines
import ZilberPink.TernaryHeight.MovingTwo

/-!
# Finiteness from transvections in small monodromy dimension

One transvection suffices under unipotent generation. Two commuting
transvections with independent increments give finiteness on any smooth
model in monodromy Lie dimension at most seven. The period-map result
keeps the properness and level conditions.
-/

namespace ZilberPink.Coordinates
open Set AffineLine DomainQuotient Fuchsian.SpinSquare Fuchsian.SpinSquare.Dimension
noncomputable section
variable {A : ModelObj} {r : ℕ} {V : Variation A.M r} {z : A.X}

/-- Finiteness on all closed inputs. The fixed part is unrestricted. -/
theorem Transvection.finite_of_return (D : V.MonodromySplit A.smooth z)
    (hu : D.moving.variation.UnipotentGenerators z) (hd : V.monodromyDimension z ≤ 7)
    {e : RationalChange r} (he : e ∈ V.monodromyGroup z) (ht : RankOneReturn e) : V.FiniteOptima := by
  have h := ternary_of_return D hd he ht
  obtain ⟨L, hL, hV⟩ := h.split_with_fixed (W := V.asWeighted) hu
  apply MovingTwo.of_monodromy_rank (z := z) (matched_of_ternary_list hL hV)
  rw [D.orbitRank_at z]
  have hh := h.domain_eq
  have := D.rank_eq
  omega

namespace BKU

/-- An arbitrary smooth base, with an arithmetic level and proper period map. -/
theorem transvection_small (S : StalkVariation A.M r) (z : A.X)
    (Γ : Subgroup (RationalChange r)) (hg : S.atlas.monodromyGroup z ≤ Γ)
    (hl : S.atlas.ArithmeticLevel A.smooth z Γ) (hp : IsProperMap (S.atlas.hodgePeriodMap hg A.smooth))
    (hu : S.atlas.UnipotentGenerators z) (hd : S.atlas.monodromyDimension z ≤ 7)
    {e : RationalChange r} (he : e ∈ S.atlas.monodromyGroup z) (ht : RankOneReturn e) :
    (maximalMembers (atypical S.atlas hg)).Finite ∧ ZilberPink.locus (atypical S.atlas hg) ≠ univ := by
  obtain ⟨D⟩ := S.atlas.exists_monodromySplit_smooth A.smooth z
  have h := Transvection.finite_of_return D (hu.moving D) hd he ht
  exact of_pullbackZilberPink (S := A) (S.atlas.pullbackZilberPink_iff.mpr h) z Γ hg hl hp

/-- Neatness on a punctured line supplies unipotent generators. -/
theorem neat_transvection_line {P : Finset ℂ} (S : StalkVariation (model P) r) (z : Space P)
    (Γ : Subgroup (RationalChange r)) (hg : S.atlas.monodromyGroup z ≤ Γ)
    (hi : Γ ≤ S.atlas.integralIdentityGroup (smooth P) z)
    (hf : Γ.relIndex (S.atlas.integralGenericGroup (smooth P) z) ≠ 0) (hn : NeatLevel Γ)
    (hp : IsProperMap (S.atlas.hodgePeriodMap hg (smooth P)))
    (hd : S.atlas.monodromyDimension z ≤ 7)
    {e : RationalChange r} (he : e ∈ S.atlas.monodromyGroup z) (ht : RankOneReturn e) :
    (maximalMembers (atypical S.atlas hg)).Finite ∧ ZilberPink.locus (atypical S.atlas hg) ≠ univ :=
  transvection_small (A := LineProduct.base P) S z Γ hg (S.atlas.arithmeticLevel_of_connected (smooth P) z hi hf)
    hp (unipotentGenerators_of_neat _ z (hn.mono hg)) hd he ht

/-- Under transvection generation only the dimensions of the individual complex
simple ideals need be bounded. No rationality assumption is needed. -/
theorem transvection_generators_line {P : Finset ℂ} (S : StalkVariation (model P) r) (z : Space P)
    (Γ : Subgroup (RationalChange r)) (hg : S.atlas.monodromyGroup z ≤ Γ)
    (hl : S.atlas.ArithmeticLevel (smooth P) z Γ) (hp : IsProperMap (S.atlas.hodgePeriodMap hg (smooth P)))
    (D : S.atlas.MonodromySplit (smooth P) z) (hu : S.atlas.TransvectionGenerators (A := LineProduct.base P) z)
    (hd : ∀ J : LieIdeal ℂ (D.movingLie ℂ), IsAtom J → Module.finrank ℂ (D.idealCoordinates J) ≤ 7) :
    (maximalMembers (atypical S.atlas hg)).Finite ∧ ZilberPink.locus (atypical S.atlas hg) ≠ univ :=
  unipotent_ternary_ideals S z Γ hg hl hp D (Transvection.ternary_of_generators (A := LineProduct.base P) D hu hd)
    hu.unipotent

end BKU
end
end ZilberPink.Coordinates

/-!
## Two independent commuting transvections suffice without a generation hypothesis
-/

namespace ZilberPink.Coordinates.Transvection
open Matrix Set Module Fuchsian.SpinSquare.Dimension
noncomputable section
variable {A : ModelObj} {r : ℕ} {V : Variation A.M r} {z : A.X} (D : V.MonodromySplit A.smooth z)

structure RationalExtremal (u : Vec D.s) : Prop where
  nonzero : u ≠ 0
  fixed : ∀ σ : ℂ ≃+* ℂ, σ ∘ u = u
  image : ((D.E.adjointMap ℂ u)^2).mulVecLin.range = Submodule.span ℂ {u}

private theorem self_zero (u : Vec D.s) : (D.E.adjointMap ℂ u).mulVec u = 0 := by
  apply (D.E.left_asMatrix ℂ).injective
  rw [D.E.adjoint_mulVec, D.moving_br_matrix, sub_self, map_zero]

variable {D} {u v : Vec D.s}

theorem RationalExtremal.value (h : RationalExtremal D u) :
    ∃ y, (D.E.adjointMap ℂ u).mulVec ((D.E.adjointMap ℂ u).mulVec y) = u := by
  have hm : u ∈ ((D.E.adjointMap ℂ u)^2).mulVecLin.range := by
    rw [h.image]; exact Submodule.subset_span (mem_singleton _)
  obtain ⟨y, hy⟩ := hm
  exact ⟨y, by rw [mulVec_mulVec,←pow_two]; exact hy⟩

theorem RationalExtremal.null (h : RationalExtremal D u) : pairing (D.moving.variation.Q z) u u = 0 := by
  let W := D.moving.variation
  let Q := (W.Q z).map (algebraMap ℚ ℂ)
  let T := D.E.adjointMap ℂ u
  have hs : T.transpose * Q = -(Q * T) :=
    W.genericLie_skew z rfl (W.lie_algebraicMonodromy_le A.smooth z (D.adjointMap_mem_monodromyLie u))
  have hq : Q*T = -(T.transpose*Q) := by rw [hs, neg_neg]
  obtain ⟨y, hy⟩ := h.value
  rw [pairing_eq_dotProduct]
  change u ⬝ᵥ Q.mulVec u = 0
  conv_lhs => rhs; rw [←hy]
  rw [mulVec_mulVec, hq, neg_mulVec, dotProduct_neg,←mulVec_mulVec, dotProduct_transpose_mulVec,
    self_zero, dotProduct_zero, neg_zero]

private theorem parallel {X : Type} [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    (S : Submodule ℂ X) (hs : finrank ℂ S ≤ 1) {x y : X} (hx : x ∈ S) (hy : y ∈ S) (hn : x ≠ 0) :
    ∃ c : ℂ, c • x = y := by
  have he : Submodule.span ℂ {x} = S := Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).mpr hx) (by rwa [finrank_span_singleton hn])
  exact Submodule.mem_span_singleton.mp (he.symm ▸ hy)

/-- On a three-dimensional ideal containing an extremal element its
adjoint has rank at least two, hence only its own line commutes with it. -/
private theorem central_line (J : LieIdeal ℂ (D.movingLie ℂ)) (hd : finrank ℂ (D.idealCoordinates J) ≤ 3)
    (h : RationalExtremal D u) (hu : u ∈ D.idealCoordinates J) (hv : v ∈ D.idealCoordinates J)
    (he : (D.E.adjointMap ℂ u).mulVec v = 0) : ∃ c : ℂ, c • u = v := by
  let S := D.idealCoordinates J
  let T := D.E.adjointMap ℂ u
  let f := T.mulVecLin.domRestrict S
  have hm (w : Vec D.s) : T.mulVec w ∈ S := by
    change D.movingLieEquiv ℂ ((D.E.adjointMap ℂ u).mulVec w) ∈ J
    rw [D.E.adjoint_mulVec, D.movingLieEquiv_br]
    exact lie_mem_left ℂ _ J _ _ hu
  obtain ⟨y, hy⟩ := h.value
  have ht : T.mulVec y ∈ f.range := by
    have ha : y ∈ D.idealCoordinates J ⊔ D.idealCoordinates J.killingCompl := by
      rw [ideal_sup_complement (A := A) D J]; trivial
    obtain ⟨a, ha, b, hb, hc⟩ := Submodule.mem_sup.mp ha
    have hz : T.mulVec b = 0 := by
      have hh : T.mulVec b ∈ D.idealCoordinates J ⊓ D.idealCoordinates J.killingCompl := by
        refine ⟨hm b, ?_⟩
        change D.movingLieEquiv ℂ ((D.E.adjointMap ℂ u).mulVec b) ∈ J.killingCompl
        rw [D.E.adjoint_mulVec, D.movingLieEquiv_br]
        exact J.killingCompl.lie_mem hb
      rwa [(coordinates_compl (A := A) D J).inf_eq_bot, Submodule.mem_bot] at hh
    exact ⟨⟨a, ha⟩, by rw [←hc, mulVec_add, hz, add_zero]; rfl⟩
  have hk : finrank ℂ f.ker ≤ 1 := by
    have hh : finrank ℂ f.range + finrank ℂ f.ker ≤ 3 := f.finrank_range_add_finrank_ker.le.trans hd
    change finrank ℂ S ≤ 3 at hd
    by_contra! hn
    have hu' : u ∈ f.range := ⟨⟨T.mulVec y, hm _⟩, hy⟩
    obtain ⟨c, hc⟩ := parallel f.range (by omega) hu' ht h.nonzero
    rw [←hc, mulVec_smul, self_zero, smul_zero] at hy
    exact h.nonzero hy.symm
  have hu' : (⟨u, hu⟩ : S) ∈ f.ker := self_zero D u
  have hv' : (⟨v, hv⟩ : S) ∈ f.ker := he
  obtain ⟨c, hc⟩ := parallel f.ker hk hu' hv' (fun hh => h.nonzero (congrArg Subtype.val hh))
  exact ⟨c, congrArg Subtype.val hc⟩

theorem finite_of_extremal_pair (hd : V.monodromyDimension z ≤ 7) (hu : RationalExtremal D u)
    (hv : RationalExtremal D v) (hc : D.E.br ℂ u v = 0) (hi : ∀ c : ℂ, c • u ≠ v) :
    V.FiniteOptima := by
  have ht := ternary_of_extremal D hd hu.nonzero hu.fixed hu.image
  have hs : D.s ≤ 6 := by rw [D.rank_eq]; have := V.monodromy_dimensions A.smooth z; omega
  apply ht.finite_le_six _ hs
  intro K hK
  rcases side D K hu.image with ha|ha
  · exact ⟨u, ha, hu.nonzero, hu.fixed, hu.null⟩
  rcases side D K hv.image with hb|hb
  · exact ⟨v, hb, hv.nonzero, hv.fixed, hv.null⟩
  have hh : finrank ℂ (D.idealCoordinates K.killingCompl) ≤ 3 := by
    have he := coordinates_compl (A := A) D K
    have := Submodule.finrank_sup_add_finrank_inf_eq (D.idealCoordinates K) (D.idealCoordinates K.killingCompl)
    rw [he.sup_eq_top, he.inf_eq_bot, finrank_top, finrank_bot, finrank_pi, Fintype.card_fin,(ht K hK).1] at this
    omega
  obtain ⟨c, he⟩ := central_line K.killingCompl hh hu ha hb ((D.E.adjoint_mulVec ℂ _ _).trans hc)
  exact (hi c he).elim

/-- The two returns can belong to arbitrary ordinary loops. -/
theorem finite_of_pair (hd : V.monodromyDimension z ≤ 7) {e f : RationalChange r}
    (he : e ∈ V.monodromyGroup z) (hf : f ∈ V.monodromyGroup z)
    (het : RankOneReturn e) (hft : RankOneReturn f) (hc : Commute e.l f.l)
    (hi : ∀ c : ℂ, c • (e.l - 1) ≠ f.l - 1) : V.FiniteOptima := by
  obtain ⟨D⟩ := V.exists_monodromySplit_smooth A.smooth z
  obtain ⟨u, hu, he', huf, hur⟩ := coordinates D he het
  obtain ⟨v, hv, hf', hvf, hvr⟩ := coordinates D hf hft
  refine finite_of_extremal_pair hd (show RationalExtremal D u from ⟨hu, huf, hur⟩) ⟨hv, hvf, hvr⟩ ?_ ?_
  · apply (D.E.left_asMatrix ℂ).injective
    rw [D.moving_br_matrix, he', hf', map_zero, sub_eq_zero]
    simp only [mul_sub, sub_mul, one_mul, mul_one, hc.eq]
    abel
  intro c hh
  exact hi c (by rw [←he',←hf',←map_smul, hh])

end
end ZilberPink.Coordinates.Transvection

namespace ZilberPink.Coordinates.BKU
open Set

theorem transvection_pair {A : ModelObj} {r : ℕ} (S : StalkVariation A.M r) (z : A.X)
    (Γ : Subgroup (RationalChange r)) (hg : S.atlas.monodromyGroup z ≤ Γ)
    (hl : S.atlas.ArithmeticLevel A.smooth z Γ) (hp : IsProperMap (S.atlas.hodgePeriodMap hg A.smooth))
    (hd : S.atlas.monodromyDimension z ≤ 7) {e f : RationalChange r}
    (he : e ∈ S.atlas.monodromyGroup z) (hf : f ∈ S.atlas.monodromyGroup z)
    (het : RankOneReturn e) (hft : RankOneReturn f) (hc : Commute e.l f.l)
    (hi : ∀ c : ℂ, c • (e.l - 1) ≠ f.l - 1) :
    (maximalMembers (atypical S.atlas hg)).Finite ∧ ZilberPink.locus (atypical S.atlas hg) ≠ univ :=
  of_pullbackZilberPink (S := A) (S.atlas.pullbackZilberPink_iff.mpr
    (Transvection.finite_of_pair (A := A) hd he hf het hft hc hi)) z Γ hg hl hp

end ZilberPink.Coordinates.BKU

/-!
## Ordinary loops supplying the two returns of the reciprocal Legendre example
-/

namespace ZilberPink.Coordinates.Transvection
open Matrix Set Module HodgeSum
noncomputable section

private theorem place_ne_zero (b : Bool) (N : Mat 2) (hn : N ≠ 0) : place 2 b N ≠ 0 := by
  intro e
  rw [←block_zero (r := 2) (s := 2)] at e
  cases b
  · exact hn (by simpa only [place_right, secondMat_block] using congrArg secondMat e)
  exact hn (by simpa only [place_left, firstMat_block] using congrArg firstMat e)

private theorem place_rank (b : Bool) (N : Mat 2) (hn : N ≠ 0) (hs : N^2 = 0) :
    (place 2 b N)^2 = 0 ∧ (place 2 b N).rank = 1 := by
  let M := place 2 b N
  let T := place 2 (!b) 1
  have hM : M^2 = 0 := by rw [pow_two,←place_mul,←pow_two, hs, map_zero]
  have hT : T*T = T := by rw [←place_mul, mul_one]
  have ht : T ≠ 0 := place_ne_zero _ _ one_ne_zero
  have hm : M ≠ 0 := place_ne_zero b N hn
  have h₁ : M*T = 0 := by cases b <;> simp only [M, T, Bool.not_false, Bool.not_true, place_left, place_right, block_mul, zero_mul, mul_zero, block_zero]
  have h₂ : T*M = 0 := by cases b <;> simp only [M, T, Bool.not_false, Bool.not_true, place_left, place_right, block_mul, zero_mul, mul_zero, block_zero]
  let f := M.mulVecLin
  have hl : f.range < f.ker := by
    apply lt_of_le_of_ne
    · rintro _ ⟨y, rfl⟩
      change M.mulVec (M.mulVec y) = 0
      rw [mulVec_mulVec,←pow_two, hM, zero_mulVec]
    intro h
    apply ht
    refine Matrix.ext_iff_mulVec.mpr fun v => ?_
    have hv : T.mulVec v ∈ f.ker := by change M.mulVec _ = 0; rw [mulVec_mulVec, h₁, zero_mulVec]
    obtain ⟨w, hw⟩ := h.symm ▸ hv
    change M.mulVec w = T.mulVec v at hw
    rw [←hT,←mulVec_mulVec,←hw, mulVec_mulVec, h₂, zero_mulVec, zero_mulVec]
  have he : finrank ℂ f.range + finrank ℂ f.ker = 4 := by
    rw [f.finrank_range_add_finrank_ker, finrank_pi, Fintype.card_fin]
  have hk := Submodule.finrank_lt_finrank_of_lt hl
  have hp : finrank ℂ f.range ≠ 0 := fun h => hm (by
    have := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp h)
    exact Matrix.ext_iff_mulVec.mpr fun y => (DFunLike.congr_fun this y).trans (zero_mulVec y).symm)
  exact ⟨hM, show finrank ℂ f.range = 1 by omega⟩

theorem pair_of_independent {A : ModelObj} (V W : Variation A.M 2) (hw : V.weight = W.weight)
    (x : A.X) (h : V.HasUnipotentLoop W x) (k : W.HasUnipotentLoop V x) :
    ∃ e ∈ (V.directSum W hw).monodromyGroup x, ∃ f ∈ (V.directSum W hw).monodromyGroup x,
      RankOneReturn e ∧ RankOneReturn f ∧ Commute e.l f.l ∧ ∀ c : ℂ, c • (e.l - 1) ≠ f.l - 1 := by
  obtain ⟨a, ha, hn, hq⟩ := (V.hasUnipotentLoop_iff_path W).mp h
  obtain ⟨b, hb, hm, hp⟩ := (W.hasUnipotentLoop_iff_path V).mp k
  let U := V.directSum W hw
  let e := U.transportChange a
  let f := U.transportChange b
  have he : e.l = block (V.transportChange a).l (1 : Mat 2) := by rw [V.directSum_transport, ha]
  have hf : f.l = block (1 : Mat 2) (W.transportChange b).l := by rw [V.directSum_transport, hb]
  have h₁ : e.l - 1 = place 2 true ((V.transportChange a).l - 1) := by
    rw [he,←block_one (r := 2) (s := 2) (R := ℂ), block_sub, sub_self, place_left]
  have h₂ : f.l - 1 = place 2 false ((W.transportChange b).l - 1) := by
    rw [hf,←block_one (r := 2) (s := 2) (R := ℂ), block_sub, sub_self, place_right]
  refine ⟨e,⟨a, rfl⟩, f,⟨b, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rw [RankOneReturn, h₁]; exact place_rank true _ (sub_ne_zero.mpr hn) hq
  · rw [RankOneReturn, h₂]; exact place_rank false _ (sub_ne_zero.mpr hm) hp
  · change e.l*f.l = f.l*e.l
    rw [he, hf, block_mul, block_mul, one_mul, one_mul, mul_one, mul_one]
  intro c hc
  rw [h₁, h₂,←map_smul] at hc
  exact sub_ne_zero.mpr hm (by simpa only [place_left, place_right, secondMat_block] using congrArg secondMat hc.symm)

open Legendre.Reciprocal in
theorem reciprocal_returns (z : Line) :
    system.monodromyDimension z = 6 ∧ system.data.p (whole Line) = 1 ∧ system.data.a (whole Line) = 2 ∧
    ∃ e ∈ system.monodromyGroup z, ∃ f ∈ system.monodromyGroup z,
      RankOneReturn e ∧ RankOneReturn f ∧ Commute e.l f.l ∧ ∀ c : ℂ, c • (e.l - 1) ≠ f.l - 1 :=
  ⟨(ranks z).1,(ranks z).2.1,(ranks z).2.2, pair_of_independent (A := ClosedFamily.plane poles)
    left.variation right.variation rfl z (first_loop z) (second_loop z)⟩

end
end ZilberPink.Coordinates.Transvection
