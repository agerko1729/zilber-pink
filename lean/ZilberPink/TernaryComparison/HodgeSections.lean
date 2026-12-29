import ZilberPink.TernaryComparison.Intermediate
import ZilberPink.HodgeTensors.Members
import ZilberPink.TernaryHeight.Blocks
import ZilberPink.PermutedSpinSystem
import ZilberPink.MatchSpinIdeal
import ZilberPink.SpinCrossPieces
import ZilberPink.TernaryComparison.LieContainment
import ZilberPink.TernaryComparison.MarkedPoints
import ZilberPink.Recenter.Joint
import ZilberPink.BKUDetectorFixed

/-!
# Comparison fields and Galois sections at one or two points

## Similarity of the ternary blocks under unipotent generation

Each rational simple ideal supports a moving subsystem. Unipotent
generators supply a rational null vector there. The split ternary
forms are all similar over the rationals.
-/

namespace ZilberPink.Fuchsian.SpinSquare
open Matrix Coordinates Set
noncomputable section

private theorem polarize {Q : Square 3 ℚ} (h : Q.transpose = Q) (u v : Vec 3) :
    pairing Q (u + v) (u + v) = pairing Q u u + pairing Q v v + 2 * pairing Q u v := by
  have hs : pairing Q v u = pairing Q u v := by
    rw [pairing_eq_dotProduct, pairing_eq_dotProduct, dotProduct_mulVec, ← h, transpose_map,
      vecMul_transpose, dotProduct_comm, ← transpose_map, h]
  rw [pairing_eq_dotProduct, mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add]
  simp only [← pairing_eq_dotProduct, hs]
  ring

theorem Isotropic.similar {Q Q' : Square 3 ℚ} (h : Isotropic Q) (h' : Isotropic Q')
    (hs : Q.transpose = Q) (hs' : Q'.transpose = Q') (hn : Q.det ≠ 0) (hn' : Q'.det ≠ 0) :
    ∃ R, Cross.Similarity Q Q' R := by
  obtain ⟨e, c, hc, he⟩ := h.coordinates hs hn
  obtain ⟨f, d, hd, hf⟩ := h'.coordinates hs' hn'
  let R := f.reverse.comp e
  have hp (v : Vec 3) : pairing Q' (R.l.mulVec v) (R.l.mulVec v) = (d/c) * pairing Q v v := by
    change pairing Q' ((f.v * e.l).mulVec v) ((f.v * e.l).mulVec v) = _
    rw [← mulVec_mulVec, ← f.pairing_pushPairing, hf, ← e.pushPairing_isometry Q v v, he,
      ← mul_assoc, div_mul_cancel₀ _ hc]
  refine ⟨R, d/c, div_ne_zero hd hc, fun u v => ?_⟩
  have hz := hp (u + v)
  rw [mulVec_add, polarize hs', polarize hs, hp, hp] at hz
  linear_combination hz / 2

namespace Dimension

/-- Unipotent generation on the moving adjoint suffices on any smooth model. -/
theorem TernaryIdeals.null_of_unipotent {A : ModelObj} {r : ℕ} {V : Variation A.M r} {z : A.X}
    {D : V.MonodromySplit A.smooth z} (h : TernaryIdeals (A := A) D)
    (hu : D.moving.variation.UnipotentGenerators z) : NullIdeals (A := A) D := by
  intro J hj
  obtain ⟨E, he, ⟨S⟩⟩ := ideal_subsystem (S := A) D J h hj (D.preserves_ideal_of_unipotent_generators J hj hu)
  have hp : 0 < S.variation.data.p (whole A.X) := by
    by_contra! hn
    have hz := D.noMonodromyInvariants.noFixedSubsystem A.smooth _ _ S (le_antisymm hn (Int.natCast_nonneg _))
    contradiction
  obtain ⟨w, hw, hq⟩ := TernaryHeight.isotropic_of_generators (A := A) hp (hu.subsystem S)
  let u : Vec 3 := fun i => (w i : ℂ)
  refine ⟨E.A.mulVec u, he ▸ E.mem_space u, ?_, ?_, ?_⟩
  · intro hv
    have hz : u = 0 := E.injective (by rw [hv, mulVec_zero])
    exact hw (funext fun i => Rat.cast_eq_zero.mp (congrFun hz i))
  · intro σ
    have ht : σ.toRingHom ∘ u = u := funext fun i => map_ratCast σ.toRingHom (w i)
    have hd : E.A.map σ.toRingHom = E.A := E.rational_A σ
    funext i
    change σ.toRingHom (E.A.mulVec u i) = _
    rw [σ.toRingHom.map_mulVec, hd, ht]
  rw [← E.pairing_form]
  change pairing (S.variation.Q z) u u = 0
  rw [pairing_eq_dotProduct]
  change (∑ i, u i * ∑ j, (S.variation.Q z i j : ℂ) * u j) = 0
  simpa only [qpair, dotProduct, mulVec, Rat.cast_sum, Rat.cast_mul, Rat.cast_zero] using
    congrArg (fun x : ℚ => (x : ℂ)) hq

end Dimension

namespace Permuted
open AffineLine
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {z : Space P}
  {D : V.MonodromySplit (smooth P) z}

theorem similar_of_null (h : Dimension.NullIdeals (A := LineProduct.base P) D)
    {J K : LieIdeal ℂ (D.movingLie ℂ)} {B C : Block D.s}
    (hJ : IsAtom J) (hB : Supported D J B) (hK : IsAtom K) (hC : Supported D K C) :
    ∃ R, Cross.Similarity B.Q C.Q R := by
  have hb := h.isotropic (L := B) hJ ⟨hB.image, hB.kills, hB.form⟩
  have hc := h.isotropic (L := C) hK ⟨hC.image, hC.kills, hC.form⟩
  obtain ⟨_, _, hf⟩ := exists_local_frame D J B hJ hB.image hB.kills z (hB.form z)
  obtain ⟨_, _, hg⟩ := exists_local_frame D K C hK hC.image hC.kills z (hC.form z)
  have hF := hf.self_of_nhds.2.1
  have hG := hg.self_of_nhds.2.1
  exact hb.similar hc hF.symmetric_three hG.symmetric_three hF.nondegenerate hG.nondegenerate

theorem TernaryIdeals.similar_of_unipotent (h : TernaryIdeals D)
    (hu : D.moving.variation.UnipotentGenerators z)
    {J K : LieIdeal ℂ (D.movingLie ℂ)} {B C : Block D.s}
    (hJ : IsAtom J) (hB : Supported D J B) (hK : IsAtom K) (hC : Supported D K C) :
    ∃ R, Cross.Similarity B.Q C.Q R :=
  similar_of_null (Dimension.TernaryIdeals.null_of_unipotent (A := LineProduct.base P) h hu) hJ hB hK hC

/-- On the punctured line neat monodromy gives unipotent meridian generators. -/
theorem TernaryIdeals.similar_of_neat (h : TernaryIdeals D) (hn : NeatLevel (V.monodromyGroup z))
    {J K : LieIdeal ℂ (D.movingLie ℂ)} {B C : Block D.s}
    (hJ : IsAtom J) (hB : Supported D J B) (hK : IsAtom K) (hC : Supported D K C) :
    ∃ R, Cross.Similarity B.Q C.Q R :=
  h.similar_of_unipotent ((unipotentGenerators_of_neat V z hn).moving D) hJ hB hK hC

end Permuted
end
end ZilberPink.Fuchsian.SpinSquare

/-!
## Membership of the arithmetic section in the point Hodge group

Use one decomposition into rational ternary ideals. We impose a
condition on the underlying quadratic forms only for two blocks
whose gradings admit a common rescaling to rational matrices.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Coordinates TernaryComparison AffineLine PathCover RiemannCover Matrix CurveAction Set
open Arithmetic DyadicOrbit.MatrixRows
noncomputable section
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {y : Space P}
    (D : V.MonodromySplit (smooth P) y)
local notation "W" => D.moving.variation

def blockGrade (B : Block D.s) (x : Space P) : Mat 3 :=
  B.proj.l (grade 0 (W).label ((W).H x x))

/-- Only the indicated marks are tested, including comparisons between marks. -/
def CompatibleAt (M : Set (Space P)) : Prop :=
  ∃ (n : ℕ) (K : Blocks W (Fin n)), (∀ i, ∃ J, IsAtom J ∧ Supported D J (K.part i)) ∧
    ∀ x ∈ M, ∀ x' ∈ M, ∀ i j, CompatibleGrades (K.part i).Q (K.part j).Q
      (blockGrade D (K.part i) x) (blockGrade D (K.part j) x')

variable {D}

theorem CompatibleAt.mono {M N : Set (Space P)} (h : CompatibleAt D M) (hNM : N ⊆ M) :
    CompatibleAt D N := by
  obtain ⟨n, K, hK, hC⟩ := h
  exact ⟨n, K, hK, fun x hx x' hx' => hC x (hNM hx) x' (hNM hx')⟩

theorem compatibleAt_of_similar (hT : TernaryIdeals D)
    (hs : ∀ {J K B C}, IsAtom J → Supported D J B → IsAtom K → Supported D K C →
      ∃ R, Cross.Similarity B.Q C.Q R) (M : Set (Space P)) : CompatibleAt D M := by
  obtain ⟨n, K, hK⟩ := exists_ternary_blocks D hT
  refine ⟨n, K, hK, fun _ _ _ _ i j _ _ _ _ => ?_⟩
  obtain ⟨J, hJ, hB⟩ := hK i
  obtain ⟨L, hL, hC⟩ := hK j
  exact hs hJ hB hL hC

theorem compatibleAt_of_neat (hT : TernaryIdeals D) (hn : NeatLevel (V.monodromyGroup y))
    (M : Set (Space P)) : CompatibleAt D M :=
  compatibleAt_of_similar hT (hT.similar_of_neat hn) M

theorem compatibleAt_of_unipotent (hT : TernaryIdeals D) (hu : (W).UnipotentGenerators y)
    (M : Set (Space P)) : CompatibleAt D M :=
  compatibleAt_of_similar hT (hT.similar_of_unipotent hu) M

theorem exists_pointBlocks {n : ℕ} (K : Blocks W (Fin n))
    (hK : ∀ i, ∃ J, IsAtom J ∧ Supported D J (K.part i)) (x : Space P) :
    ∃ L : PolarizedBlocks (W).label ((W).Q x) ((W).H x x) (Fin n), L.part = K.part := by
  choose J hJ hB using hK
  choose a F hS hp hq hi using fun i => (hB i).point_frame (hJ i) x
  exact ⟨⟨K.part, a, F, hp, hS, K.total, fun i => (hB i).form x, hq, hi⟩, rfl⟩

theorem blockGrade_eq {I : Type} [Fintype I] {x : Space P}
    (L : PolarizedBlocks (W).label ((W).Q x) ((W).H x x) I) (i : I) :
    blockGrade D (L.part i) x = grade 0 (L.label i) (L.frame i) :=
  MTQuotient.Compatible.l_grade (L.quotient i)

variable {h : (identityCover P).projection.Arithmetic} {hy : (model P).AlgebraicPoint y}
    (S : IntegralExtension (h.galoisAction hy) (D.moving.variation.dyadicPi y))
    {b : punctured P} (hb : (model P).AlgebraicPoint (mark b))
    (U : (identityCover P).projection.MarkedPair (mark b) y (S.curveMark hb))
    (γ : Path ((model P).point (mark b)) ((model P).point y)) (ι : ℚ_[2] →+* ℂ)

set_option maxHeartbeats 900000

theorem section_isometry {p : S.curveMark hb} (hp : p ∈ S.markFour hb U γ) :
    inComplex (S.localAction hb U γ) ι p ∈ formIsometries ((W).Q (mark b)) := by
  have hX := (D.rebase (mark b)).moving.variation.genericGroup_le_isometries (mark b) rfl
    (section_generic S hb U γ ι hp)
  rwa [D.rebase_Q] at hX

/-- Every local principal section belongs to the full point group in
the original moving lattice, under any embedding of the dyadic field. -/
theorem section_point (hT : TernaryIdeals D) (hc : CompatibleAt D {mark b})
    {p : S.curveMark hb} (hp : p ∈ S.markFour hb U γ) :
    inComplex (S.localAction hb U γ) ι p ∈ (W).markedGroup (mark b) (mark b) := by
  obtain ⟨n, K, hK, hc⟩ := hc
  obtain ⟨L, hL⟩ := exists_pointBlocks K hK (mark b)
  rw [← hL] at hK hc
  have hm : L.Compatible := fun i j => by
    rw [← blockGrade_eq L i, ← blockGrade_eq L j]
    exact hc _ rfl _ rfl i j
  have hF := (W).polarized (mark b) (mark b) ((W).covers (mark b))
  refine L.dyadic_mem hF hm (onIntegers ι) (onIntegers_injective ι)
    ((PrincipalLevel.mem_levelFour _ _).mp (S.markFour_local hb U γ hp))
    (section_isometry S hb U γ ι hp) (section_normalizer S hb U γ ι hT hp) ?_
  intro i j R hR h
  obtain ⟨J, hJ, hB⟩ := hK i
  obtain ⟨J', hJ', hC⟩ := hK j
  exact section_similitude S hb hb U U γ γ ι hB hJ hC hJ' hR
    ((L.insert_hodge h).maps_step hF.basis hF.basis 1) hp hp rfl

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-! ## Ternary summands in a pair of polarized fibers -/

namespace ZilberPink.Coordinates.TernaryComparison.PolarizedBlocks
open Matrix HodgeSum Fuchsian.SpinSquare Fuchsian.SpinSquare.Permuted
open private FlagJets.Recenter.sections_sum FlagJets.Recenter.lifts FlagJets.Recenter.section_eq
  from ZilberPink.Recenter.Joint
noncomputable section
variable {r : ℕ}

private def proj (r : ℕ) : Fin 2 → MTQuotient (r + r) r := ![projLeft r r, projRight r r]

private theorem project (X : Fin 2 → Mat r) (i : Fin 2) :
    (proj r i).q * block (X 0) (X 1) = X i * (proj r i).q := by
  fin_cases i
  · exact project_left _ _
  · exact project_right _ _

private theorem lift (X : Fin 2 → Mat r) (i : Fin 2) :
    (proj r i).sectionMap * X i = block (X 0) (X 1) * (proj r i).sectionMap := by
  fin_cases i
  · exact (FlagJets.Recenter.lifts _ _).1
  · exact (FlagJets.Recenter.lifts _ _).2

private theorem section_transpose (i : Fin 2) : (proj r i).sectionMap.transpose = (proj r i).q := by
  have h : (proj r i).q.transpose = (proj r i).sectionMap := by
    fin_cases i <;> exact FlagJets.Recenter.section_eq _
  rw [← h, transpose_transpose]

variable {Q : Fin 2 → Matrix (Fin r) (Fin r) ℚ}

private theorem section_pairing (i : Fin 2) (u v : Vec r) :
    pairing (block (Q 0) (Q 1)) ((proj r i).sectionMap.mulVec u) ((proj r i).sectionMap.mulVec v) =
      pairing (Q i) u v := by
  rw [pairing_eq_dotProduct, pairing_eq_dotProduct, dotProduct_mulVec, vecMul_mulVec,
    ← dotProduct_mulVec, mulVec_mulVec, section_transpose, block_map,
    project (fun j => (Q j).map (algebraMap ℚ ℂ)), Matrix.mul_assoc, (proj r i).right_inv, Matrix.mul_one]

theorem block_isometry {X Y : Mat r} {P R : Matrix (Fin r) (Fin r) ℚ}
    (hX : X ∈ formIsometries P) (hY : Y ∈ formIsometries R) :
    block X Y ∈ formIsometries (block P R) := by
  have ht : (block X Y).transpose = block X.transpose Y.transpose := by
    ext i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [transpose_apply, block_ll, block_lr, block_rl, block_rr]
  exact ⟨by rw [block_det]; exact mul_ne_zero hX.1 hY.1,
    by rw [ht, block_map, block_mul, block_mul, hX.2, hY.2]⟩

variable {a : Fin r → ℤ} {F : Fin 2 → Mat r} {I : Type} [Fintype I]
    (L : ∀ k, PolarizedBlocks a (Q k) (F k) I) (hF : ∀ k, Polarized 0 a (Q k) (F k))

def pair : PolarizedBlocks (Fin.append a a) (block (Q 0) (Q 1)) (block (F 0) (F 1)) (Fin 2 × I) where
  part p := ⟨((L p.1).part p.2).proj.comp (proj r p.1), ((L p.1).part p.2).Q⟩
  label p := (L p.1).label p.2
  frame p := (L p.1).frame p.2
  polarized p := (L p.1).polarized p.2
  shape p := (L p.1).shape p.2
  total := by
    have ht (k) : ∑ i, (((L k).part i).proj.comp (proj r k)).sectionMap *
        (((L k).part i).proj.comp (proj r k)).q = (proj r k).sectionMap * (proj r k).q := by
      have he (J : MTQuotient r 3) : (J.comp (proj r k)).sectionMap * (J.comp (proj r k)).q =
          (proj r k).sectionMap * (J.sectionMap * J.q) * (proj r k).q := by
        simp only [MTQuotient.comp, Matrix.mul_assoc]
      simp_rw [he]
      rw [← Matrix.sum_mul, ← Matrix.mul_sum, (L k).total, Matrix.mul_one]
    rw [Fintype.sum_prod_type]
    simp only [ht, Fin.sum_univ_two]
    exact FlagJets.Recenter.sections_sum _ _
  form p u v := by
    simp only [MTQuotient.comp, ← mulVec_mulVec, section_pairing]
    exact (L p.1).form p.2 u v
  quotient p z hz := by
    rw [torus_block _ _ _ (hF 0).basis (hF 1).basis]
    simp only [MTQuotient.comp, Matrix.mul_assoc]
    rw [project (fun k => torusOperator 0 a (F k) z), ← Matrix.mul_assoc, (L p.1).quotient p.2 z hz,
      Matrix.mul_assoc]
  inclusion p z hz := by
    rw [torus_block _ _ _ (hF 0).basis (hF 1).basis]
    simp only [MTQuotient.comp, Matrix.mul_assoc]
    rw [(L p.1).inclusion p.2 z hz, ← Matrix.mul_assoc, lift (fun k => torusOperator 0 a (F k) z),
      Matrix.mul_assoc]

theorem pair_equivariant (X : Fin 2 → Mat r)
    (h : ∀ k l i j (R : RationalChange 3), Cross.Similarity ((L k).part i).Q ((L l).part j).Q R →
      WeightZeroMap R.l ((L k).label i) ((L k).frame i) ((L l).label j) ((L l).frame j) →
      let U := BetweenBlocks.insert ((L k).part i) ((L l).part j) R.l
      X l * U = U * X k) :
    (pair L hF).Equivariant (block (X 0) (X 1)) := by
  rintro ⟨k, i⟩ ⟨l, j⟩ R hR hm
  let U := BetweenBlocks.insert ((L k).part i) ((L l).part j) R.l
  have ht : BetweenBlocks.insert ((pair L hF).part (k, i)) ((pair L hF).part (l, j)) R.l =
      (proj r l).sectionMap * U * (proj r k).q := by
    simp only [pair, BetweenBlocks.insert, U, MTQuotient.comp, Matrix.mul_assoc]
  have he : X l * U = U * X k := h k l i j R hR hm
  rw [ht]
  change _ * _ = _ * _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← lift, Matrix.mul_assoc (proj r l).sectionMap, he]
  simp only [Matrix.mul_assoc, project]

end
end ZilberPink.Coordinates.TernaryComparison.PolarizedBlocks

/-!
## Joint point-group membership of two marked sections

The two section matrices lie over the same absolute Galois element.
The hypothesis compares all relevant ternary summands, including
summands at different marks.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Coordinates TernaryComparison AffineLine PathCover RiemannCover Matrix CurveAction Set
open Arithmetic DyadicOrbit.MatrixRows HodgeSum
open private compose from ZilberPink.TernaryComparison.LieAlgebras
noncomputable section
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {y : Space P}
    {D : V.MonodromySplit (smooth P) y}
    {h : (identityCover P).projection.Arithmetic} {hy : (model P).AlgebraicPoint y}
    (S : IntegralExtension (h.galoisAction hy) (D.moving.variation.dyadicPi y))
    {b c : punctured P}
    (hb : (model P).AlgebraicPoint (mark b)) (hc : (model P).AlgebraicPoint (mark c))
    (U : (identityCover P).projection.MarkedPair (mark b) y (S.curveMark hb))
    (U' : (identityCover P).projection.MarkedPair (mark c) y (S.curveMark hc))
    (γ : Path ((model P).point (mark b)) ((model P).point y))
    (δ : Path ((model P).point (mark c)) ((model P).point y))
    (ι : ℚ_[2] →+* ℂ)
local notation "W" => D.moving.variation

set_option maxHeartbeats 1000000

theorem section_pair_point (hT : TernaryIdeals D) (hm : CompatibleAt D {mark b, mark c})
    {p : S.curveMark hb} {q : S.curveMark hc}
    (hp : p ∈ S.markFour hb U γ) (hq : q ∈ S.markFour hc U' δ) (he : p.val = q.val) :
    block (inComplex (S.localAction hb U γ) ι p) (inComplex (S.localAction hc U' δ) ι q) ∈
      ((W).frozenPair (mark b)).markedGroup (mark c) (mark c) := by
  let z : Fin 2 → Space P := ![mark b, mark c]
  let X : Fin 2 → Mat D.s := ![inComplex (S.localAction hb U γ) ι p, inComplex (S.localAction hc U' δ) ι q]
  obtain ⟨n, K, hK, hm⟩ := hm
  choose L hL using fun k => exists_pointBlocks K hK (z k)
  let F := fun k => (W).H (z k) (z k)
  have hF (k) : Polarized 0 (W).label ((W).Q (z k)) (F k) := (W).polarized _ _ ((W).covers _)
  let T := PolarizedBlocks.pair L hF
  have hz (k) : z k ∈ ({mark b, mark c} : Set (Space P)) := by fin_cases k <;> simp [z]
  have ht : T.Compatible := by
    rintro ⟨k, i⟩ ⟨l, j⟩
    change CompatibleGrades ((L k).part i).Q ((L l).part j).Q
      (grade 0 ((L k).label i) ((L k).frame i)) (grade 0 ((L l).label j) ((L l).frame j))
    rw [← blockGrade_eq, ← blockGrade_eq, hL, hL]
    exact hm _ (hz k) _ (hz l) i j
  have hmaps (k l : Fin 2) (B C : Block D.s) (J J' : LieIdeal ℂ (D.movingLie ℂ))
      (hJ : IsAtom J) (hB : Supported D J B) (hJ' : IsAtom J') (hC : Supported D J' C)
      (R : RationalChange 3) (hR : Cross.Similarity B.Q C.Q R)
      (hstep : MapsTo (BetweenBlocks.insert B C R.l).mulVec (step (W).label (F k) 1)
        (step (W).label (F l) 1)) :
      X l * BetweenBlocks.insert B C R.l = BetweenBlocks.insert B C R.l * X k := by
    fin_cases k <;> fin_cases l
    · exact section_similitude S hb hb U U γ γ ι hB hJ hC hJ' hR hstep hp hp rfl
    · exact section_similitude S hb hc U U' γ δ ι hB hJ hC hJ' hR hstep hp hq he
    · exact section_similitude S hc hb U' U δ γ ι hB hJ hC hJ' hR hstep hq hp he.symm
    · exact section_similitude S hc hc U' U' δ δ ι hB hJ hC hJ' hR hstep hq hq rfl
  have heq : T.Equivariant (block (X 0) (X 1)) := by
    apply PolarizedBlocks.pair_equivariant L hF X
    intro k l i j R hR h
    obtain ⟨J, hJ, hB⟩ := hK i
    obtain ⟨J', hJ', hC⟩ := hK j
    rw [← hL k] at hB
    rw [← hL l] at hC
    have hW := compose (compose ((L l).inclusion j) h) ((L k).quotient i)
    exact hmaps k l _ _ J J' hJ hB hJ' hC R hR (hW.maps_step (hF k).basis (hF l).basis 1)
  have hX := PolarizedBlocks.block_isometry (section_isometry S hb U γ ι hp) (section_isometry S hc U' δ ι hq)
  have hn := section_pair_normalizer S hb hc U U' γ δ ι hT hp hq he
  obtain ⟨_, hG, hmem, hl⟩ := T.envelope ((hF 0).block (hF 1)) ht hX hn heq
  exact hG.dyadic_block_mem_of_lie _ (onIntegers ι) (onIntegers_injective ι)
    ((PrincipalLevel.mem_levelFour _ _).mp (S.markFour_local hb U γ hp))
    ((PrincipalLevel.mem_levelFour _ _).mp (S.markFour_local hc U' δ hq)) hl hmem

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-!
## One family of principal fields for the marked point groups

Over the common chart field the two principal kernels each cost at
most the size of the space of matrices modulo four. The bound is
linear in the degree of the joint field of the two marks.
-/

namespace ZilberPink.Coordinates.CurveAction.IntegralExtension
open RiemannCover PrincipalLevel
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {P : Finset ℂ} {G : M.CurveProjection P} {h : G.Arithmetic}
    {x y z : X} {V : Variation M r} {hy : M.AlgebraicPoint y}
    (S : IntegralExtension (h.galoisAction hy) (V.dyadicPi y))

private theorem principal_relative (hx : M.AlgebraicPoint x) (A : G.MarkedPair x y (S.curveMark hx))
    (γ : Path (M.point x) (M.point y)) {H R : Subgroup GalQ}
    (he : H = (S.markFour hx A γ).map (S.curveMark hx).subtype) (hl : R ≤ S.curveMark hx) :
    H ≤ S.curveMark hx ∧ H.relIndex R ≤ 4^(r * r) := by
  have hi : S.markFour hx A γ = levelFour (S.τ.comp (S.atCurve hx A γ)) := by
    ext g
    change S.atCurve hx A γ g ∈ levelFour S.τ ↔ _
    rw [mem_levelFour, mem_levelFour]
    rfl
  have hr : H.relIndex (S.curveMark hx) = (S.markFour hx A γ).index := by
    change (H.comap (S.curveMark hx).subtype).index = _
    rw [he, Subgroup.comap_map_eq_self_of_injective (S.curveMark hx).subtype_injective]
  obtain ⟨hp, hk⟩ := index_levelFour (S.τ.comp (S.atCurve hx A γ))
  rw [← hi, ← hr] at hp hk
  refine ⟨?_, (Subgroup.relIndex_le_of_le_right hl hp.ne').trans hk⟩
  rw [he]
  rintro _ ⟨u, _, rfl⟩
  exact u.property

/-- Uniform relative cost of imposing two level conditions.
The two normalized chart fields may overlap arbitrarily. -/
theorem joint_principal_degree (hx : M.AlgebraicPoint x) (hz : M.AlgebraicPoint z)
    (A : G.MarkedPair x y (S.curveMark hx)) (B : G.MarkedPair z y (S.curveMark hz))
    (γ : Path (M.point x) (M.point y)) (δ : Path (M.point z) (M.point y))
    {L N : IntermediateField ℚ Kbar} [FiniteDimensional ℚ L] [FiniteDimensional ℚ N]
    (he : L.fixingSubgroup = (S.markFour hx A γ).map (S.curveMark hx).subtype)
    (hf : N.fixingSubgroup = (S.markFour hz B δ).map (S.curveMark hz).subtype) :
    Module.finrank ℚ ↥(L ⊔ N) ≤ (4^(r * r) * 4^(r * r) * S.curveGround.index) *
      Module.finrank ℚ ↥(h.chartField hx ⊔ h.chartField hz) := by
  haveI : IsAlgClosure ℚ Kbar := algebraicClosure.isAlgClosure ℚ ℂ
  haveI : IsGalois ℚ Kbar := ⟨⟩
  let R := S.curveMark hx ⊓ S.curveMark hz
  obtain ⟨ha, ha'⟩ := S.principal_relative hx A γ he (R := R) inf_le_left
  obtain ⟨hb, hb'⟩ := S.principal_relative hz B δ hf (R := R) inf_le_right
  have hh : L.fixingSubgroup ⊓ N.fixingSubgroup ≤ R := inf_le_inf ha hb
  have hr : R = S.curveGround ⊓ (h.chartField hx ⊔ h.chartField hz).fixingSubgroup := by
    rw [IntermediateField.fixingSubgroup_sup]
    unfold R curveMark
    rw [inf_inf_inf_comm, inf_idem]
  rw [(L ⊔ N).finrank_eq_fixingSubgroup_index, IntermediateField.fixingSubgroup_sup,
    ← Subgroup.relIndex_mul_index hh, mul_assoc]
  refine Nat.mul_le_mul (Subgroup.relIndex_inf_le.trans (Nat.mul_le_mul ha' hb')) ?_
  rw [hr, (h.chartField hx ⊔ h.chartField hz).finrank_eq_fixingSubgroup_index]
  exact Subgroup.index_inf_le

end
end ZilberPink.Coordinates.CurveAction.IntegralExtension

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Coordinates AffineLine PathCover RiemannCover CurveAction Matrix DyadicOrbit.MatrixRows Set
open private coordinate_adjoin from ZilberPink.TernaryComparison.MarkedPoints
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {y : Space P}
    {D : V.MonodromySplit (smooth P) y}
    {h : (identityCover P).projection.Arithmetic} {hy : (model P).AlgebraicPoint y}
    (S : IntegralExtension (h.galoisAction hy) (D.moving.variation.dyadicPi y))
    {b c : punctured P} (hb : (model P).AlgebraicPoint (mark b))
local notation "W" => D.moving.variation

/-- A single field for the mark, independent of paths and embeddings. -/
structure PrincipalMark where
  pair : (identityCover P).projection.MarkedPair (mark b) y (S.curveMark hb)
  field : IntermediateField ℚ Kbar
  finite : FiniteDimensional ℚ field
  chart : h.chartField hb ≤ field
  principal : ∀ γ : Path ((model P).point (mark b)) ((model P).point y),
    field.fixingSubgroup = (S.markFour hb pair γ).map (S.curveMark hb).subtype

private theorem chartField_map :
    (h.chartField hb).map Kbar.val = IntermediateField.adjoin ℚ {b.val} := by
  rw [← coordinate_adjoin b]
  erw [IntermediateField.adjoin_map ℚ _ Kbar.val, ← range_comp]
  rfl

namespace PrincipalMark

variable {S hb} {hc : (model P).AlgebraicPoint (mark c)}
    (L : PrincipalMark S hb) (N : PrincipalMark S hc)
    (γ : Path ((model P).point (mark b)) ((model P).point y))
    (δ : Path ((model P).point (mark c)) ((model P).point y))
    (ι : ℚ_[2] →+* ℂ) {g : GalQ}

theorem joint_degree :
    Module.finrank ℚ ↥(L.field ⊔ N.field) ≤ (4^(D.s * D.s) * 4^(D.s * D.s) * S.curveGround.index) *
      Module.finrank ℚ (IntermediateField.adjoin ℚ {b.val, c.val}) := by
  haveI := L.finite
  haveI := N.finite
  letI := (model P).pathConnected_points
  have hi := S.joint_principal_degree hb hc L.pair N.pair (PathConnectedSpace.somePath _ _)
    (PathConnectedSpace.somePath _ _) (L.principal _) (N.principal _)
  let K := h.chartField hb ⊔ h.chartField hc
  have hk : K.map Kbar.val = IntermediateField.adjoin ℚ {b.val, c.val} := by
    unfold K
    erw [IntermediateField.map_sup, chartField_map, chartField_map, ← IntermediateField.adjoin_union,
      singleton_union]
  erw [← hk, ←(K.equivMap Kbar.val).toLinearEquiv.finrank_eq]
  exact hi

def lift (hg : g ∈ L.field.fixingSubgroup) : S.curveMark hb :=
  ⟨g, by
    letI := (model P).pathConnected_points
    rw [L.principal (PathConnectedSpace.somePath _ _)] at hg
    obtain ⟨u, _, rfl⟩ := hg
    exact u.property⟩

theorem lift_principal (hg : g ∈ L.field.fixingSubgroup) :
    L.lift hg ∈ S.markFour hb L.pair γ := by
  obtain ⟨u, hu, e⟩ := (L.principal γ) ▸ hg
  exact (Subtype.ext e : u = L.lift hg) ▸ hu

def matrix (hg : g ∈ L.field.fixingSubgroup) : Mat D.s :=
  inComplex (S.localAction hb L.pair γ) ι (L.lift hg)

/-- These actions preserve a common fourth-order line given by
`HodgeTensors.fourth_invariant`, without a similarity hypothesis. -/
theorem intermediate (hT : TernaryIdeals D) (hg : g ∈ L.field.fixingSubgroup) :
    L.matrix γ ι hg ∈ HodgeTensors.intermediateIsometries (B := LineProduct.base P) W (mark b) := by
  have hp := L.lift_principal γ hg
  exact ⟨section_isometry S hb L.pair γ ι hp,
    fun _ hr hK ha hl => section_normalizes_intermediate S hb L.pair γ ι hT hp hr hK ha hl⟩

theorem pair_intermediate (hT : TernaryIdeals D)
    (hg : g ∈ L.field.fixingSubgroup) (hg' : g ∈ N.field.fixingSubgroup) :
    HodgeSum.block (L.matrix γ ι hg) (N.matrix δ ι hg') ∈
      HodgeTensors.intermediateIsometries (B := LineProduct.base P) ((W).frozenPair (mark b)) (mark c) := by
  have hp := L.lift_principal γ hg
  have hq := N.lift_principal δ hg'
  refine ⟨TernaryComparison.PolarizedBlocks.block_isometry (section_isometry S hb L.pair γ ι hp)
    (section_isometry S hc N.pair δ ι hq), ?_⟩
  exact fun _ hr hK ha hl =>
    section_pair_normalizes_intermediate S hb hc L.pair N.pair γ δ ι hT hp hq rfl hr hK ha hl

theorem point (hT : TernaryIdeals D) (hm : CompatibleAt D {mark b})
    (hg : g ∈ L.field.fixingSubgroup) :
    L.matrix γ ι hg ∈ (W).markedGroup (mark b) (mark b) :=
  section_point S hb L.pair γ ι hT hm (L.lift_principal γ hg)

theorem pair_point (hT : TernaryIdeals D) (hm : CompatibleAt D {mark b, mark c})
    (hg : g ∈ L.field.fixingSubgroup) (hg' : g ∈ N.field.fixingSubgroup) :
    HodgeSum.block (L.matrix γ ι hg) (N.matrix δ ι hg') ∈
      ((W).frozenPair (mark b)).markedGroup (mark c) (mark c) :=
  section_pair_point S hb hc L.pair N.pair γ δ ι hT hm (L.lift_principal γ hg)
    (N.lift_principal δ hg') rfl

/-- The same field works in every tensor format, with no bound on
the coordinates of the integral Hodge tensor. -/
theorem tensor_fixed (hT : TernaryIdeals D) (hm : CompatibleAt D {mark b})
    (hg : g ∈ L.field.fixingSubgroup) {m k : ℕ} {v : Tensor.Word D.s m k → ℂ}
    (hv : v ∈ Tensor.hodgeVectors 0 (W).label ((W).H (mark b) (mark b)) m k 0) :
    (Tensor.rho m k (L.matrix γ ι hg)).mulVec v = v :=
  ((Tensor.BKUDetector.hodge_iff_fixed ((W).polarized _ _ ((W).covers _)).basis v).mp hv).2
    _ (L.point γ ι hT hm hg)

theorem pair_tensor_fixed (hT : TernaryIdeals D) (hm : CompatibleAt D {mark b, mark c})
    (hg : g ∈ L.field.fixingSubgroup) (hg' : g ∈ N.field.fixingSubgroup)
    {m k : ℕ} {v : Tensor.Word (D.s + D.s) m k → ℂ}
    (hv : v ∈ Tensor.hodgeVectors 0 ((W).frozenPair (mark b)).label
      (((W).frozenPair (mark b)).H (mark c) (mark c)) m k 0) :
    (Tensor.rho m k (HodgeSum.block (L.matrix γ ι hg) (N.matrix δ ι hg'))).mulVec v = v := by
  let F := (W).frozenPair (mark b)
  exact ((Tensor.BKUDetector.hodge_iff_fixed (F.polarized _ _ (F.covers _)).basis v).mp hv).2
    _ (L.pair_point N γ δ ι hT hm hg hg')

end PrincipalMark

variable (D) (hP : ∀ t ∈ P, IsAlgebraic ℚ t)
local notation "galois" => PolynomialCover.arithmetic (identityCover P) hP

/-- One integral extension for the generic comparison and all point
comparisons. Each pair uses the compositum of the same individual fields. -/
theorem principal_marks (hy : (model P).AlgebraicPoint y) (hT : TernaryIdeals D) :
    ∃ (S : IntegralExtension ((galois).galoisAction hy) ((W).dyadicPi y))
      (s : (W).GenericMark y (whole (Space P))) (A : ℕ)
      (L : ∀ (b : punctured P) (hb : (model P).AlgebraicPoint (mark b)), PrincipalMark S hb),
      (∀ d, Tensor.LineComparison S.atFour (W).weight (W).label s.frame d) ∧
      (∀ b hb, Module.finrank ℚ (L b hb).field ≤ A * (minpoly ℚ b.val).natDegree) ∧
      ∀ b c hb hc, Module.finrank ℚ ↥((L b hb).field ⊔ (L c hc).field) ≤
        A * Module.finrank ℚ (IntermediateField.adjoin ℚ {b.val, c.val}) := by
  obtain ⟨S, s, A, hs, H⟩ := marked_comparison D hP hy hT
  have hL (b : punctured P) (hb : (model P).AlgebraicPoint (mark b)) :
      ∃ L : PrincipalMark S hb, Module.finrank ℚ L.field ≤ A * (minpoly ℚ b.val).natDegree := by
    obtain ⟨U, L, hf, hl, hd, he⟩ := H b hb
    exact ⟨⟨U, L, hf, hl, fun γ => (he γ).1⟩, hd⟩
  choose L hl using hL
  let B := 4^(D.s * D.s) * 4^(D.s * D.s) * S.curveGround.index
  refine ⟨S, s, max A B, L, hs, fun b hb => (hl b hb).trans (Nat.mul_le_mul_right _ (le_max_left _ _)), ?_⟩
  exact fun b c hb hc => ((L b hb).joint_degree (L c hc)).trans (Nat.mul_le_mul_right _ (le_max_right _ _))

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
