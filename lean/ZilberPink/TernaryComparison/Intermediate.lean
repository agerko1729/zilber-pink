import ZilberPink.HodgeHeight.ProjectorSpan
import ZilberPink.TernaryComparison.MarkedPoints
import ZilberPink.TernaryComparison.LieContainment
import ZilberPink.BKUJointBlocks
import ZilberPink.SpinDimensionIndex

/-!
# Normalization of intermediate Lie algebras in the moving adjoint

## Intertwiners of ternary Hodge maps

If the pulled-back polarization is not proportional to the source polarization,
the middle axis is rational. Every infinitesimal isometry intertwining the map
with an infinitesimal isometry on the target annihilates this axis.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Cross
open Matrix Coordinates Rotation
open private proportions from ZilberPink.TernaryComparison.Similitudes
noncomputable section

variable {Q Q' : Square 3 ℚ} {a b : Fin 3 → ℤ} {B C T : Mat 3}
local notation "ι" => algebraMap ℚ ℂ

/-- A skew matrix remaining skew after its rows are rescaled vanishes on
each column whose scale occurs just once. -/
private theorem isolated_column {M : Mat 3} {d : Vec 3} {j : Fin 3}
    (hM : M.transpose = -M) (hD : (diagonal d * M).transpose = -(diagonal d * M))
    (hd : ∀ i ≠ j, d i ≠ d j) (i : Fin 3) : M i j = 0 := by
  by_cases h : i = j
  · subst i
    have he : M j j = -M j j := congrArg (fun A : Mat 3 => A j j) hM
    linear_combination he / 2
  rw [transpose_mul, hM, diagonal_transpose, neg_mul, neg_inj] at hD
  have he := congrFun (congrFun hD i) j
  rw [mul_diagonal, diagonal_mul, mul_comm (M i j)] at he
  by_contra hn
  exact hd i h (mul_right_cancel₀ hn he.symm)

/-- The exceptional axis is common to every compatible pair of skew operators. -/
theorem zero_or_similarity_or_axis (hB : Polarized 0 a Q B) (hC : Polarized 0 b Q' C)
    (hs : Shape a) (hr : ∀ σ : ℂ ≃+* ℂ, T.map σ = T) (ht : WeightZeroMap T a B b C) :
    T = 0 ∨ (∃ R : RationalChange 3, R.l = T ∧ Similarity Q Q' R) ∨
      ∃ v : Vec 3, v ≠ 0 ∧ v ∈ piece a B 0 ∧ (∀ i, ∃ q : ℚ, (q : ℂ) = v i) ∧
        ∀ X Y : Mat 3, X.transpose * Q.map ι = -(Q.map ι * X) →
          Y.transpose * Q'.map ι = -(Q'.map ι * Y) → T * X = Y * T → X.mulVec v = 0 := by
  by_cases hn : ∀ v ∈ piece a B 0, (∀ i, ∃ q : ℚ, (q : ℂ) = v i) → v = 0
  · rcases zero_or_similarity hB hC hs hn
      (fun i j => rational_of_fixed fun σ => congrFun (congrFun (hr σ) i) j) ht with hz|hR
    · exact Or.inl hz
    exact Or.inr (Or.inl hR)
  push Not at hn
  obtain ⟨v, hv, hrat, hv₀⟩ := hn
  let P := Q.map ι
  let K := T.transpose * Q'.map ι * T
  have hP : P.transpose = P := congrArg (fun A : Square 3 ℚ => A.map ι) hB.symmetric_three
  have sym (F S : Mat 3) (h : S.transpose = S) :
      (F.transpose * S * F).transpose = F.transpose * S * F := by
    rw [transpose_mul, transpose_mul, transpose_transpose, h, mul_assoc]
  have hK : K.transpose = K := sym T _ (congrArg (fun A : Square 3 ℚ => A.map ι) hC.symmetric_three)
  have hu (i) : T.mulVec (B.col i) ∈ piece b C (a i) :=
    ht.maps_piece hB.basis hC.basis _ (column_in_piece a B i)
  have horth (i j) (h : a i + a j ≠ 0) : (B.transpose * K * B) i j = 0 := by
    have hh := hC.orthogonal _ _ _ _ (hu i) (hu j) h
    rw [pairing_eq_dotProduct, dotProduct_mulVec, vecMul_mulVec, ← dotProduct_mulVec, mulVec_mulVec] at hh
    rw [mul_assoc]
    exact hh
  have hb : IsUnit B := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hB.basis)
  have hb' : IsUnit B.transpose := (isUnit_iff_isUnit_det _).mpr
    (by rw [det_transpose]; exact isUnit_iff_ne_zero.mpr hB.basis)
  have hp : IsUnit P := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (form_det hB))
  obtain ⟨J⟩ := exists_indices hB hs
  obtain ⟨d, α, he, hα⟩ := proportions J
    ((isUnit_iff_isUnit_det _).mp ((hb'.mul hp).mul hb)).ne_zero
    (sym B P hP) (sym B K hK) (fun _ _ h => gram_zero hB h) horth
  simp only [mul_assoc] at he
  have he' := hb'.mul_left_cancel he
  by_cases hd : d J.j = α
  · have hc : d = fun _ => α := funext fun i => by
      by_cases h : i = J.j
      · rwa [h]
      exact hα i h
    have hk : K = α • P := by
      apply hb.mul_right_cancel
      rw [he', hc, ← smul_one_eq_diagonal, mul_smul_comm, mul_one, mul_smul_comm, smul_mul_assoc]
    have hpair (u w) : pairing Q' (T.mulVec u) (T.mulVec w) = α * pairing Q u w := by
      rw [pairing_eq_dotProduct, pairing_eq_dotProduct, dotProduct_mulVec, vecMul_mulVec,
        ← dotProduct_mulVec, mulVec_mulVec, show T.transpose * Q'.map ι * T = _ from hk,
        smul_mulVec, dotProduct_smul, smul_eq_mul]
    by_cases ha : α = 0
    · left
      have hr' : T.map (starRingEnd ℂ) = T := hr (starRingAut (R := ℂ))
      have ht' (w : Vec 3) : star (T.mulVec w) = T.mulVec (star w) := by
        funext i
        simpa only [hr'] using (starRingEnd ℂ).map_mulVec T w i
      have hz (i) : T.mulVec (B.col i) = 0 := by
        by_contra h
        have hh := hC.positive _ _ (hu i) h
        rw [ht', hpair, ha, zero_mul, mul_zero, Complex.zero_re] at hh
        exact lt_irrefl _ hh
      apply hb.mul_right_cancel
      rw [zero_mul]
      exact Matrix.ext fun i j => congrFun (hz j) i
    have hdet : T.det ≠ 0 := by
      intro hz
      have h := congrArg det hk
      rw [show K = _ from rfl, det_mul, hz, mul_zero, det_smul] at h
      exact mul_ne_zero (pow_ne_zero _ ha) (form_det hB) h.symm
    obtain ⟨R, rfl⟩ := RankZeroTorus.rationalChange_of_fixed hdet hr
    exact Or.inr (Or.inl ⟨R, rfl, α, ha, hpair⟩)
  refine Or.inr (Or.inr ⟨v, hv₀, hv, hrat, ?_⟩)
  intro X Y hx hy hxy
  have hxk : X.transpose * K = -(K * X) := by
    simp only [K, ← mul_assoc, ← transpose_mul, hxy]
    rw [transpose_mul, mul_assoc T.transpose Y.transpose, hy]
    simp only [mul_neg, neg_mul, mul_assoc, hxy]
  have skew (S : Mat 3) (h : S.transpose = S) (h' : X.transpose * S = -(S * X)) :
      (B.transpose * S * X * B).transpose = -(B.transpose * S * X * B) := by
    simp only [transpose_mul, transpose_transpose, h, ← mul_assoc]
    rw [mul_assoc B.transpose X.transpose, h', mul_neg, neg_mul, ← mul_assoc]
  let M := B.transpose * P * X * B
  have hD : diagonal d * M = B.transpose * K * X * B := by
    have hh := congrArg Matrix.transpose he'
    simp only [transpose_mul, diagonal_transpose, hK, hP] at hh
    simp only [M, hh, mul_assoc]
  obtain ⟨u, hu₀, rfl⟩ := hv
  apply mulVec_injective_of_isUnit (hb'.mul hp)
  rw [mulVec_zero, mulVec_mulVec, mulVec_mulVec]
  change M.mulVec u = 0
  ext i
  change ∑ k, M i k * u k = 0
  refine Finset.sum_eq_zero fun k _ => ?_
  by_cases h : k = J.j
  · subst k
    rw [isolated_column (M := M) (skew P hP hx) (hD.symm ▸ skew K hK hxk)
      (fun l hl => (hα l hl).trans_ne (Ne.symm hd)) i, zero_mul]
  rw [hu₀ k (fun e => h (J.injective (e.trans J.hj.symm))), mul_zero]

end
end ZilberPink.Fuchsian.SpinSquare.Cross

/-!
## Normalization of intermediate Lie algebras

Pull the Lie algebra back by the adjoint representation. Its
orthogonal projector commutes with each of its inner derivations.
It suffices to check arithmetic equivariance on individual vectors
whose derivations commute with the Hodge map being tested.
-/

namespace ZilberPink.Coordinates
open Matrix GradingProjector PlaneVariation
open private HodgeCommutant.commute_proj from ZilberPink.HodgeHeight.ProjectorSpan
noncomputable section
variable {r : ℕ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {F : Mat r}

theorem normalizes_of_inner_equivariance (hF : Polarized 0 a Q F) (J : Vec r →ₗ[ℂ] Mat r)
    (hrJ : ∀ (σ : ℂ ≃+* ℂ) v, J (σ ∘ v) = (J v).map σ)
    (hJ : ∀ u v, J ((J u).mulVec v) = J u * J v - J v * J u)
    (ht : ∀ z : ℂ, z ≠ 0 → ∀ v, let T := torusOperator 0 a F z
      J (T.mulVec v) = T * J v * T⁻¹)
    {X : Mat r} (hx : X.det ≠ 0) (hX : ∀ v, J (X.mulVec v) = X * J v * X⁻¹)
    (he : ∀ (A : Mat r), (∀ σ : ℂ ≃+* ℂ, A.map σ = A) → WeightZeroMap A a F a F →
      ∀ v, A * J v = J v * A → X.mulVec (A.mulVec v) = A.mulVec (X.mulVec v))
    {L : Submodule ℂ (Mat r)} (hr : RationalSpace L) (hc : GradingLie.Closed L)
    (hg : grade 0 a F ∈ L) (hl : L ≤ J.range)
    (hs : ∀ Y ∈ L, Y.transpose * Q.map (algebraMap ℚ ℂ) = -(Q.map (algebraMap ℚ ℂ) * Y)) :
    X ∈ normalizer L := by
  let U := L.comap J
  have hR : ∀ (σ : ℂ ≃+* ℂ) v, v ∈ U → σ ∘ v ∈ U := by
    intro σ v hv
    change J (σ ∘ v) ∈ L
    rw [hrJ]
    exact hr σ _ hv
  have hn := GradingLie.point_normalizes hF.basis hr hc hg
  obtain ⟨P, hp⟩ := exists_projector hF U hR (by
    intro z hz v hv
    change J _ ∈ L
    rw [ht z hz]
    exact (hn (torus_le_pointGroup _ _ _ (torusOperator_mem _ _ _ hF.basis hz))).2 _ hv)
  refine ⟨hx, fun Y hy => ?_⟩
  obtain ⟨v, rfl⟩ := hl hy
  have hm : Set.MapsTo (J v).mulVec U U := by
    intro w hw
    change J _ ∈ L
    rw [hJ]
    exact hc _ hy _ hw
  have ha : P.val * J v = J v * P.val := HodgeCommutant.commute_proj P hF.form_unit (J v) (-J v)
    (by rw [transpose_neg, neg_mul, hs _ hy, neg_neg]) hm
    (fun _ hw => by rw [neg_mulVec]; exact U.neg_mem (hm hw))
  have hh := he P.val P.rational hp v ha
  rw [P.fixes v hy] at hh
  rw [← hX, hh]
  exact P.lands _

end
end ZilberPink.Coordinates

/-!
## Equivariance of rational Hodge maps on specified inner derivations

The source vector need not define a point Hodge direction. Its
inner derivation must intertwine the tested map with an inner
derivation at the target.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Coordinates AffineLine PathCover RiemannCover Matrix CurveAction Filter Set
open HalfTurns Arithmetic DyadicOrbit.MatrixRows
open private TernaryComparison.respects TernaryComparison.lie_commute from ZilberPink.TernaryComparison.LieContainment
open private compose from ZilberPink.TernaryComparison.LieAlgebras
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {y : Space P}
    {D : V.MonodromySplit (smooth P) y}
    {J K : LieIdeal ℂ (D.movingLie ℂ)} {B C : Block D.s}
    {b c : punctured P}

local notation "W" => D.moving.variation
local notation "ad" => D.E.adjointMap ℂ
local notation "φ" => algebraMap ℚ ℂ

private theorem inner_projection (hB : Supported D J B) :
    ∀ A ∈ (W).genericGroup y, Commute A (B.proj.sectionMap * B.proj.q) := by
  obtain ⟨b, rfl⟩ : ∃ b : punctured P, y = mark b := by
    refine ⟨⟨coord y, coord_notMem y⟩, ?_⟩
    exact coord_injective (by simp)
  exact fun _ h => hB.commute_projection h

private theorem inner_skew (hB : Supported D J B) (u : Vec D.s) :
    (B.proj.l (ad u)).transpose * B.Q.map φ = -(B.Q.map φ * B.proj.l (ad u)) := by
  have h := (W).lie_algebraicMonodromy_le (smooth P) y (D.adjointMap_mem_monodromyLie u)
  exact TernaryComparison.block_lie_skew B ((W).rational_genericGroup (smooth P) y)
    (inner_projection hB) (hB.form y) h ((W).genericLie_skew y rfl h)

private theorem inner_axis (hB : Supported D J B) (hJ : IsAtom J) (u : Vec D.s)
    {v : Vec 3} (hv : v ≠ 0) (h : (B.proj.l (ad u)).mulVec v = 0) :
    ∃ c : ℂ, B.proj.q.mulVec u = c • v := by
  have hz : (ad u).mulVec (B.proj.sectionMap.mulVec v) = 0 := by
    rw [mulVec_mulVec, (Block.traceless_inner D B hB.image u).lift, ← mulVec_mulVec, h, mulVec_zero]
  apply hB.centralizer_projection hJ hv
  apply D.adjointMap_injective ℂ
  have he := congrArg (ad) hz
  rw [D.E.adjoint_mulVec, D.adjointCoordinates.bracket, map_zero, sub_eq_zero] at he
  rw [D.E.adjoint_mulVec, D.adjointCoordinates.bracket, he, sub_self, map_zero]

private theorem inner_restrict (hB : Supported D J B) (hC : Supported D K C)
    {A : Mat D.s} {u v : Vec D.s} (h : A * ad u = ad v * A) :
    BetweenBlocks.restrict B C A * B.proj.l (ad u) = C.proj.l (ad v) * BetweenBlocks.restrict B C A := by
  have ht := (Block.traceless_inner D B hB.image u).lift
  have hc := TernaryComparison.respects (TernaryComparison.lie_commute
    (inner_projection hC) ((W).lie_algebraicMonodromy_le (smooth P) y (D.adjointMap_mem_monodromyLie v)))
  unfold BetweenBlocks.restrict
  rw [Matrix.mul_assoc, ← ht, ← Matrix.mul_assoc, Matrix.mul_assoc C.proj.q, h,
    ← Matrix.mul_assoc, hc]
  simp only [Matrix.mul_assoc]

variable {h : (identityCover P).projection.Arithmetic} {hy : (model P).AlgebraicPoint y}
    (S : IntegralExtension (h.galoisAction hy) (D.moving.variation.dyadicPi y))
    (hb : (model P).AlgebraicPoint (mark b)) (hc : (model P).AlgebraicPoint (mark c))
    (U : (identityCover P).projection.MarkedPair (mark b) y (S.curveMark hb))
    (U' : (identityCover P).projection.MarkedPair (mark c) y (S.curveMark hc))
    (γ : Path ((model P).point (mark b)) ((model P).point y))
    (δ : Path ((model P).point (mark c)) ((model P).point y))
    (ι : ℚ_[2] →+* ℂ)

theorem section_on_inner (hT : TernaryIdeals D)
    {A : Mat D.s} (hrA : ∀ σ : ℂ ≃+* ℂ, A.map σ = A)
    (hA : WeightZeroMap A (W).label ((W).H (mark b) (mark b)) (W).label ((W).H (mark c) (mark c)))
    {p : S.curveMark hb} {q : S.curveMark hc}
    (hp : p ∈ S.markFour hb U γ) (hq : q ∈ S.markFour hc U' δ) (e : p.val = q.val)
    {v v' : Vec D.s} (ha : A * ad v = ad v' * A) :
    (inComplex (S.localAction hc U' δ) ι q).mulVec (A.mulVec v) =
      A.mulVec ((inComplex (S.localAction hb U γ) ι p).mulVec v) := by
  classical
  let X := inComplex (S.localAction hb U γ) ι p
  let Y := inComplex (S.localAction hc U' δ) ι q
  obtain ⟨n, L, hL⟩ := exists_ternary_blocks D hT
  let E (i : Fin n) := (L.part i).proj.sectionMap * (L.part i).proj.q
  have ht : ∑ i, E i = 1 := L.total
  have hi (i : Fin n) : (Y * A * E i).mulVec v = (A * X * E i).mulVec v := by
    obtain ⟨J, hJ, hB⟩ := hL i
    obtain ⟨a, F, hs, hf, hf₁, hf₂⟩ := hB.point_frame hJ (mark b)
    by_cases hm : ∃ w ∈ piece a F 0, (∀ t, ∃ d : ℚ, (d : ℂ) = w t) ∧
        ∃ k : ℂ, (L.part i).proj.q.mulVec v = k • w
    · obtain ⟨w, hw, hr, hv⟩ := hm
      exact rational_axis_component hrA hA (section_vectors S hb U γ ι hT hp)
        (section_vectors S hc U' δ ι hT hq) hf hf₂ hr hw hv
    have hj (j : Fin n) : Y * (E j * A * E i) = E j * A * E i * X := by
      obtain ⟨K, hK, hC⟩ := hL j
      obtain ⟨a', F', _, hf', hf₁', hf₂'⟩ := hC.point_frame hK (mark c)
      let T := BetweenBlocks.restrict (L.part i) (L.part j) A
      have hw : WeightZeroMap T a F a' F' := compose (compose hf₁' hA) hf₂
      have hr (σ : ℂ ≃+* ℂ) : T.map σ = T := by
        simp only [T, BetweenBlocks.restrict, Matrix.map_mul, MTQuotient.rational_q, hrA,
          MTQuotient.rational_section]
      have he : E j * A * E i = BetweenBlocks.insert (L.part i) (L.part j) T := by
        simp only [E, T, BetweenBlocks.restrict, BetweenBlocks.insert, Matrix.mul_assoc]
      rw [he]
      rcases Cross.zero_or_similarity_or_axis hf hf' hs hr hw with h₀ | ⟨R, hR, hsim⟩ | ⟨w, hn, hz, hrat, hh⟩
      · rw [h₀, BetweenBlocks.insert, Matrix.mul_zero, Matrix.zero_mul, mul_zero, zero_mul]
      · rw [← hR] at hw ⊢
        have hmap := compose (compose hf₂' hw) hf₁
        exact section_similitude S hb hc U U' γ δ ι hB hJ hC hK hsim
          (hmap.maps_step ((W).polarized _ _ ((W).covers _)).basis ((W).polarized _ _ ((W).covers _)).basis 1)
          hp hq e
      · have hh' := hh _ _ (inner_skew hB v) (inner_skew hC v') (inner_restrict hB hC ha)
        exact (hm ⟨w, hz, hrat, inner_axis hB hJ v hn hh'⟩).elim
    have hh := Finset.sum_congr rfl (fun j (_ : j ∈ Finset.univ) => hj j)
    simp only [← Finset.mul_sum, ← Finset.sum_mul, ht, one_mul] at hh
    have hc' : X * E i = E i * X :=
      ((hB.rebase (mark b)).commute_projection (section_generic S hb U γ ι hp)).eq
    rw [mul_assoc, hh, mul_assoc A, mul_assoc A, hc']
  have hsum := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hi i)
  simpa only [← sum_mulVec, ← Finset.mul_sum, ht, mul_one, mulVec_mulVec] using hsum

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-!
## Arithmetic sections and intermediate Lie algebras

Assume the moving Lie algebra has rational ternary simple ideals.
At an algebraic mark, the local principal section normalizes every
rational Lie subalgebra of the generic Lie algebra containing the
marked grading. In a frozen pair, equivariance on the four components
of the projector gives the same assertion for the joint Lie algebra.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Coordinates AffineLine HodgeSum Matrix
open private Permuted.conjugate part part_commutes left_action right_action
  from ZilberPink.TernaryComparison.LieAlgebras
noncomputable section
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {z : Space P}
    (D : V.MonodromySplit (smooth P) z)
local notation "W" => D.moving.variation
local notation "J" => D.E.adjointMap ℂ

private theorem rational_adjoint (σ : ℂ ≃+* ℂ) (v : Vec D.s) :
    (J) (σ ∘ v) = ((J) v).map σ := by
  ext i j
  change (∑ k, (D.E.structureMatrix (Segre.index i j) k : ℂ) * σ (v k)) =
    σ (∑ k, (D.E.structureMatrix (Segre.index i j) k : ℂ) * v k)
  simp only [map_sum, map_mul, map_intCast]

private theorem inner_bracket (u v : Vec D.s) :
    (J) (((J) u).mulVec v) = (J) u * (J) v - (J) v * (J) u := by
  rw [D.E.adjoint_mulVec, D.adjointCoordinates.bracket]

private theorem generic_inner (x : Space P) :
    lieSpace ((W).rational_genericGroup (smooth P) x) ≤ (J).range := by
  rw [D.adjointMap_range]
  exact fun _ ht => D.lie_bracketGroup_le (lieSpace_mono _ D.E.rational_bracketGroup
    ((D.fullLie.generic_le_at x).trans (GroupRigidity.monodromy_preserves_bracket D x)) ht)

private theorem pair_generic_inner (x y : Space P) :
    lieSpace (((W).frozenPair x).rational_genericGroup (smooth P) y) ≤ (pairAdjoint D).range := by
  let f := (model P).regular_const (model P) x
  let U := (W).pullback f
  intro T hT
  obtain ⟨hl, hr⟩ := U.generic_projections (B := LineProduct.base P) W y rfl
  have hu := (W).pullback_genericGroup_le (A := LineProduct.base P) (B := LineProduct.base P) f y
  obtain ⟨v, hv⟩ := generic_inner D x (lieSpace_mono _ _ hu (hl.le ⟨T, hT, rfl⟩))
  obtain ⟨w, hw⟩ := generic_inner D y (hr.le ⟨T, hT, rfl⟩)
  refine ⟨Fin.append v w, ?_⟩
  change block ((J) (left _)) ((J) (right _)) = _
  rw [left_append, right_append, hv, hw]
  exact (JointCentralizer.generic_blocks (B := LineProduct.base P) U W rfl y T hT).symm

private def InnerIntertwines (x y : Space P) (X Y : Mat D.s) : Prop :=
  ∀ {A : Mat D.s}, (∀ σ : ℂ ≃+* ℂ, A.map σ = A) →
    WeightZeroMap A (W).label ((W).H x x) (W).label ((W).H y y) →
    ∀ {v w}, A * (J) v = (J) w * A → Y.mulVec (A.mulVec v) = A.mulVec (X.mulVec v)

private theorem pair_normalizes_intermediate (x y : Space P) {X Y : Mat D.s}
    (hX : X ∈ D.E.bracketGroup) (hY : Y ∈ D.E.bracketGroup)
    (hxx : InnerIntertwines D x x X X) (hxy : InnerIntertwines D x y X Y)
    (hyx : InnerIntertwines D y x Y X) (hyy : InnerIntertwines D y y Y Y)
    {L : Submodule ℂ (Mat (D.s + D.s))} (hr : RationalSpace L) (hc : GradingLie.Closed L)
    (hg : grade 0 ((W).frozenPair x).label (((W).frozenPair x).H y y) ∈ L)
    (hl : L ≤ lieSpace (((W).frozenPair x).rational_genericGroup (smooth P) y)) :
    block X Y ∈ normalizer L := by
  let F := (W).frozenPair x
  have ht (t : ℂ) : torusOperator 0 F.label (F.H y y) t =
      block (torusOperator 0 (W).label ((W).H x x) t) (torusOperator 0 (W).label ((W).H y y) t) :=
    torus_block _ _ _ ((W).polarized x x ((W).covers x)).basis ((W).polarized y y ((W).covers y)).basis t
  have hb (v) : pairAdjoint D v = block ((J) (left v)) ((J) (right v)) := rfl
  refine normalizes_of_inner_equivariance (F.polarized y y (F.covers y)) (pairAdjoint D) ?_ ?_ ?_
    (by rw [block_det]; exact mul_ne_zero hX.1 hY.1) (Permuted.conjugate D hX hY) ?_
    hr hc hg (hl.trans (pair_generic_inner D x y)) (fun _ h => F.genericLie_skew y rfl (hl h))
  · intro σ v
    change block ((J) (σ ∘ left v)) ((J) (σ ∘ right v)) = _
    rw [rational_adjoint, rational_adjoint]
    exact (block_map _ _ σ.toRingHom).symm
  · intro v w
    simp only [hb, left_mulVec, right_mulVec, inner_bracket, block_mul, block_sub]
  · intro t h v
    rw [ht]
    exact Permuted.conjugate D (torus_bracket D ((W).covers x) h) (torus_bracket D ((W).covers y) h) v
  intro A hrA hA v he
  have hrat (i j) (σ : ℂ ≃+* ℂ) : (part A i j).map σ = part A i j :=
    congrArg (fun T => part T i j) (hrA σ)
  let H := fun i => cond i ((W).H y y) ((W).H x x)
  have hm (i j) : WeightZeroMap (part A i j) (W).label (H j) (W).label (H i) := by
    intro t ht'
    have hh := hA t ht'
    rw [ht] at hh
    have hp := part_commutes hh i j
    cases i <;> cases j <;> exact hp
  rw [hb] at he
  have hj := part_commutes he
  apply HodgeSum.ext_vec
  · rw [left_mulVec, left_action, left_action, mulVec_add, left_mulVec, right_mulVec,
      hxx (hrat false false) (hm false false) (hj false false),
      hyx (hrat false true) (hm false true) (hj false true)]
  rw [right_mulVec, right_action, right_action, mulVec_add, left_mulVec, right_mulVec,
    hxy (hrat true false) (hm true false) (hj true false),
    hyy (hrat true true) (hm true true) (hj true true)]

open PathCover RiemannCover CurveAction Arithmetic DyadicOrbit.MatrixRows
variable {D} {h : (identityCover P).projection.Arithmetic} {hz : (model P).AlgebraicPoint z}
    (S : IntegralExtension (h.galoisAction hz) (D.moving.variation.dyadicPi z))
    {b c : punctured P}
    (hb : (model P).AlgebraicPoint (mark b)) (hc : (model P).AlgebraicPoint (mark c))
    (U : (identityCover P).projection.MarkedPair (mark b) z (S.curveMark hb))
    (U' : (identityCover P).projection.MarkedPair (mark c) z (S.curveMark hc))
    (γ : Path ((model P).point (mark b)) ((model P).point z))
    (δ : Path ((model P).point (mark c)) ((model P).point z))
    (ι : ℚ_[2] →+* ℂ)
local notation "Z" => D.moving.variation.frozenPair (mark b)

/-- The same principal subgroup works for every intermediate Lie algebra. -/
theorem section_normalizes_intermediate (hT : TernaryIdeals D)
    {p : S.curveMark hb} (hp : p ∈ S.markFour hb U γ)
    {L : Submodule ℂ (Mat D.s)} (hr : RationalSpace L) (hL : GradingLie.Closed L)
    (hg : grade 0 (W).label ((W).H (mark b) (mark b)) ∈ L)
    (hl : L ≤ lieSpace ((W).rational_genericGroup (smooth P) (mark b))) :
    inComplex (S.localAction hb U γ) ι p ∈ normalizer L := by
  have hX := section_bracket S hb U γ ι hp
  refine normalizes_of_inner_equivariance ((W).polarized _ _ ((W).covers (mark b))) (J)
    (rational_adjoint D) (inner_bracket D) ?_ hX.1 (GroupRigidity.adjoint_conjugate D.E hX) ?_
    hr hL hg (hl.trans (generic_inner D _)) (fun _ ht => (W).genericLie_skew _ rfl (hl ht))
  · intro t ht v
    exact GroupRigidity.adjoint_conjugate D.E (torus_bracket D ((W).covers (mark b)) ht) v
  intro A hrA hA v ha
  exact section_on_inner S hb hb U U γ γ ι hT hrA hA hp hp rfl ha

/-- Both sections must lift the same absolute Galois element. -/
theorem section_pair_normalizes_intermediate (hT : TernaryIdeals D)
    {p : S.curveMark hb} {q : S.curveMark hc}
    (hp : p ∈ S.markFour hb U γ) (hq : q ∈ S.markFour hc U' δ) (e : p.val = q.val)
    {L : Submodule ℂ (Mat (D.s + D.s))} (hr : RationalSpace L) (hL : GradingLie.Closed L)
    (hg : grade 0 (Z).label ((Z).H (mark c) (mark c)) ∈ L)
    (hl : L ≤ lieSpace ((Z).rational_genericGroup (smooth P) (mark c))) :
    block (inComplex (S.localAction hb U γ) ι p) (inComplex (S.localAction hc U' δ) ι q) ∈
      normalizer L := by
  refine pair_normalizes_intermediate D _ _ (section_bracket S hb U γ ι hp)
    (section_bracket S hc U' δ ι hq) ?_ ?_ ?_ ?_ hr hL hg hl
  · exact fun {A} hr hA {v w} ha => section_on_inner S hb hb U U γ γ ι hT hr hA hp hp rfl ha
  · exact fun {A} hr hA {v w} ha => section_on_inner S hb hc U U' γ δ ι hT hr hA hp hq e ha
  · exact fun {A} hr hA {v w} ha => section_on_inner S hc hb U' U δ γ ι hT hr hA hq hp e.symm ha
  · exact fun {A} hr hA {v w} ha => section_on_inner S hc hc U' U' δ δ ι hT hr hA hq hq rfl ha

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
