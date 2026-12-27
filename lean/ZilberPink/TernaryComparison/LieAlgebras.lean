import ZilberPink.TernaryComparison.Similitudes

/-!
# Normalizing point Lie algebras

A summand with a rational Hodge axis contributes at most that axis to
the point Lie algebra in adjoint coordinates. On the remaining summands
the similitude test applies. This controls the rational orthogonal
projector. For a frozen pair, compare all four components of the joint
projector using only the point Lie subspace in each source.
-/

/-! ## The point Hodge Lie algebra in the moving adjoint coordinates -/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Coordinates AffineLine PlaneVariation Matrix GradingProjector Set
noncomputable section
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {z : Space P}
    (D : V.MonodromySplit (smooth P) z) (x : Space P)
local notation "W" => D.moving.variation
local notation "J" => D.E.adjointMap ℂ

def pointCoordinates : Submodule ℂ (Vec D.s) := ((W).pointLieSpace x).comap (J)

theorem pointCoordinates_defined : Defined (pointCoordinates D x) := by
  intro σ w hw
  have he : (J) (σ ∘ w) = ((J) w).map σ := by
    let T := D.E.structureMatrix.map (Int.castRingHom ℂ)
    have ht : T.map σ.toRingHom = T := by ext; simp [T]
    have hm : T.mulVec (σ ∘ w) = σ ∘ T.mulVec w := by
      funext k
      change _ = σ.toRingHom (T.mulVec w k)
      rw [σ.toRingHom.map_mulVec, ht]
      rfl
    change EndHodge.unpack (T.mulVec (σ ∘ w)) = _
    rw [hm]
    rfl
  change (J) (σ ∘ w) ∈ (W).pointLieSpace x
  rw [he]
  exact GradingLie.rational_lie _ σ _ hw

theorem pointCoordinates_projector :
    ∃ A : Projector ((W).Q x) (pointCoordinates D x),
      WeightZeroMap A.val (W).label ((W).H x x) (W).label ((W).H x x) := by
  have hb := (W).polarized x x ((W).covers x)
  obtain ⟨A, h⟩ := exists_projector hb (pointCoordinates D x) (pointCoordinates_defined D x) (by
    intro t ht w hw
    change (J) ((torusOperator 0 (W).label ((W).H x x) t).mulVec w) ∈ (W).pointLieSpace x
    have hj := GroupRigidity.adjoint_conjugate D.E (torus_bracket D ((W).covers x) ht) w
    change (J) ((torusOperator 0 D.moving.label (D.moving.H x x) t).mulVec w) ∈ (W).pointLieSpace x
    rw [hj]
    have hg := rational_pointGroup 0 (W).label ((W).H x x) hb.basis
    have hn := GradingLie.point_normalizes hb.basis (GradingLie.rational_lie hg) (GradingLie.closed_lie hg)
      (grade_mem_lie 0 (W).label ((W).H x x) hb.basis)
    exact (hn (torus_le_pointGroup _ _ _ (torusOperator_mem _ _ _ hb.basis ht))).2 _ hw)
  exact ⟨A, h⟩

theorem point_normalizer_of_coordinates {X : Mat D.s} (he : X ∈ D.E.bracketGroup)
    (hx : MapsTo X.mulVec (pointCoordinates D x) (pointCoordinates D x)) :
    X ∈ normalizer ((W).pointLieSpace x) := by
  refine ⟨he.1, fun U hu => ?_⟩
  obtain ⟨w, rfl⟩ := D.moving_point_inner (A:= LineProduct.base P) x hu
  rw [← GroupRigidity.adjoint_conjugate D.E he w]
  exact hx hu

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-! On a supported ternary ideal the centralizer of a nonzero vector
projects to its line, including at ramified period points. -/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Matrix Coordinates AffineLine Set Function
noncomputable section

open private double_hat from ZilberPink.Recenter.Joint

private theorem skew_kernel {S : Mat 3} (hs : S.transpose = -S) (hn : S ≠ 0)
    {u v : Vec 3} (hu : u ≠ 0) (he : S.mulVec u = 0) (hv : S.mulVec v = 0) :
    ∃ c : ℂ, v = c • u := by
  let a : Vec 3 := ![S 2 1, S 0 2, S 1 0]
  have e (i j : Fin 3) : S j i = - S i j := congrArg (fun T : Mat 3 => T i j) hs
  have d (i : Fin 3) : S i i = 0 := by linear_combination (e i i) / 2
  have h : Joint.hat a = S := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Joint.hat, a, d, e 1 0, e 0 2, e 2 1]
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! hh
    exact hn (by rw [←h, show a = 0 from funext hh, map_zero])
  have hc (w : Vec 3) (hw : S.mulVec w = 0) : ∃ b : ℂ, w = b • a := by
    have hh := double_hat (Pi.single i 1) a w
    rw [h, ←mulVec_mulVec, hw, mulVec_zero, single_one_dotProduct, single_one_dotProduct] at hh
    refine ⟨(a i)⁻¹ * w i, ?_⟩
    rw [←smul_smul, sub_eq_zero.mp hh.symm, smul_smul, inv_mul_cancel₀ hi, one_smul]
  obtain ⟨c, hc'⟩ := hc u he
  obtain ⟨b, hb⟩ := hc v hv
  have hn' : c ≠ 0 := fun t => hu (by rw [hc', t, zero_smul])
  exact ⟨b / c, by rw [hc', smul_smul, div_mul_cancel₀ _ hn', hb]⟩

variable {r : ℕ} {P : Finset ℂ} {z : Space P} {V : Variation (model P) r}
    {D : V.MonodromySplit (smooth P) z} {J : LieIdeal ℂ (D.movingLie ℂ)} {B : Block D.s}

local notation "W" => D.moving.variation

theorem Supported.inner_eq_extension (hB : Supported D J B) (u : Vec 3) :
    let A := D.E.adjointMap ℂ (B.proj.sectionMap.mulVec u)
    A = B.extend (B.proj.l A) := by
  let A := D.E.adjointMap ℂ (B.proj.sectionMap.mulVec u)
  have hA : A * B.proj.sectionMap = B.proj.sectionMap * B.proj.l A :=
    (Block.traceless_inner D B hB.image _).lift
  change A = B.proj.sectionMap * B.proj.l A * B.proj.q
  rw [←hA]
  refine Matrix.ext_iff_mulVec.mpr fun y => ?_
  have hy : y ∈ D.idealCoordinates J ⊔ D.idealCoordinates J.killingCompl := by
    rw [ideal_sup_complement]; trivial
  obtain ⟨v, hv, w, hw, rfl⟩ := Submodule.mem_sup.mp hy
  haveI := D.isKilling_movingLie ℂ
  have hz : A.mulVec w = 0 := (D.E.adjoint_mulVec ℂ _ _).trans
    (br_disjoint D J J.isCompl_killingCompl.disjoint (hB.lands u) hw)
  simp only [←mulVec_mulVec, mulVec_add, hB.kills w hw, hB.fixes hv, hz, mulVec_zero, add_zero]

theorem Supported.centralizer_projection (hB : Supported D J B) (hJ : IsAtom J)
    {u : Vec 3} (hn : u ≠ 0) {y : Vec D.s}
    (hy : (D.E.adjointMap ℂ (B.proj.sectionMap.mulVec u)).mulVec y = 0) :
    ∃ c : ℂ, B.proj.q.mulVec y = c • u := by
  let K := B.proj.sectionMap
  let A := D.E.adjointMap ℂ (K.mulVec u)
  let X := B.proj.l A
  let Q := ((W).Q z).map (algebraMap ℚ ℂ)
  let S := B.Q.map (algebraMap ℚ ℂ) * X
  have he : A = K * X * B.proj.q := hB.inner_eq_extension u
  have hX : X ≠ 0 := by
    intro hx
    have ha : A = 0 := by rw [he, hx, Matrix.mul_zero, Matrix.zero_mul]
    apply hn
    apply B.section_injective
    apply D.adjointMap_injective ℂ
    simpa only [mulVec_zero, map_zero] using ha
  have hS : S ≠ 0 := by
    intro hs
    apply hX
    have hd : (B.Q.map (algebraMap ℚ ℂ)).det ≠ 0 := by
      change ((algebraMap ℚ ℂ).mapMatrix B.Q).det ≠ 0
      rw [←(algebraMap ℚ ℂ).map_det]
      exact (map_ne_zero _).mpr (hB.nondegenerate hJ)
    have hh := congrArg (fun T : Mat 3 => (B.Q.map (algebraMap ℚ ℂ))⁻¹ * T) hs
    simpa only [S, ←mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd), one_mul, mul_zero] using hh
  have hQ : B.Q.map (algebraMap ℚ ℂ) = K.transpose * Q * K := by
    have ha (v u : Vec 3) : dotProduct v ((B.Q.map (algebraMap ℚ ℂ)).mulVec u) =
        dotProduct v ((K.transpose * Q * K).mulVec u) := by
      rw [←pairing_eq_dotProduct, hB.form z, pairing_eq_dotProduct, ←mulVec_mulVec, ←mulVec_mulVec,
        dotProduct_mulVec v, vecMul_transpose]
    ext i j
    simpa only [mulVec_single_one, single_one_dotProduct, col_apply] using ha (Pi.single i 1) (Pi.single j 1)
  have hA : A * K = K * X := (Block.traceless_inner D B hB.image _).lift
  have hf : S = K.transpose * (Q * A) * K := by
    simp only [S, hQ, Matrix.mul_assoc, hA]
  have hd : A.transpose * Q = -(Q * A) :=
    (W).genericLie_skew z rfl
      ((W).lie_algebraicMonodromy_le (smooth P) z (D.adjointMap_mem_monodromyLie _))
  have hs : Q.transpose = Q := SpinFull.form_symm ((W).polarized _ _ ((W).covers z)) rfl
  have hsk : S.transpose = -S := by
    simp only [hf, transpose_mul, transpose_transpose, hs, hd, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
  have hk (v : Vec D.s) (hv : A.mulVec v = 0) : S.mulVec (B.proj.q.mulVec v) = 0 := by
    have hh : X.mulVec (B.proj.q.mulVec v) = 0 := by
      apply B.section_injective
      simpa only [he, ←mulVec_mulVec, mulVec_zero] using hv
    simp only [S, ←mulVec_mulVec, hh, mulVec_zero]
  have hz : A.mulVec (K.mulVec u) = 0 := by
    rw [show A = D.E.adjointMap ℂ (K.mulVec u) from rfl, D.E.adjoint_mulVec]
    apply (D.movingLieEquiv ℂ).injective
    rw [D.movingLieEquiv_br, lie_self, map_zero]
  have hw := hk _ hz
  rw [mulVec_mulVec u, B.proj.right_inv, one_mulVec] at hw
  exact skew_kernel hsk hS hn hw (hk y hy)

theorem Supported.cm_projection (hB : Supported D J B) (hJ : IsAtom J)
    {x : Space P} {u : Vec 3} (hn : u ≠ 0) (hr : ∀ i, ∃ q : ℚ, (q : ℂ) = u i)
    (hu : B.proj.sectionMap.mulVec u ∈ piece (W).label ((W).H x x) 0)
    {y : Vec D.s} (hy : D.E.adjointMap ℂ y ∈ (W).pointLieSpace x) :
    ∃ c : ℂ, B.proj.q.mulVec y = c • u := by
  let t := B.proj.sectionMap.mulVec u
  let A := D.E.adjointMap ℂ t
  have ht (σ : ℂ ≃+* ℂ) : σ ∘ t = t := by
    have huσ : σ ∘ u = u := by
      funext i
      obtain ⟨q, hq⟩ := hr i
      simp only [Function.comp_apply, ←hq, map_ratCast]
    have hh := funext (σ.toRingHom.map_mulVec B.proj.sectionMap u)
    change σ ∘ t = (B.proj.sectionMap.map σ).mulVec (σ ∘ u) at hh
    rw [B.proj.rational_section, huσ] at hh
    exact hh
  have hrat (σ : ℂ ≃+* ℂ) : A.map σ = A := by
    ext i j
    change σ (∑ k, (D.E.structureMatrix (Segre.index i j) k : ℂ) * t k) =
      ∑ k, (D.E.structureMatrix (Segre.index i j) k : ℂ) * t k
    have hh (k) : σ (t k) = t k := congrFun (ht σ) k
    simp only [map_sum, map_mul, map_intCast, hh]
  have hB' := ((W).polarized x x ((W).covers x)).basis
  have h : WeightZeroMap A (W).label ((W).H x x) (W).label ((W).H x x) := by
    intro s hs
    let T := torusOperator 0 (W).label ((W).H x x) s
    have hT : T ∈ D.E.bracketGroup := torus_bracket D ((W).covers x) hs
    have hf : T.mulVec t = t := by
      simpa only [zpow_zero, one_smul] using (weightZero_piece_iff hB' 0 t).mp hu s hs
    have he := GroupRigidity.adjoint_conjugate D.E hT t
    rw [hf] at he
    change A = T * A * T⁻¹ at he
    change A * T = T * A
    nth_rewrite 1 [he]
    rw [mul_assoc, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hT.1), mul_one]
  have hc : (D.E.adjointMap ℂ y) * A = A * (D.E.adjointMap ℂ y) :=
    Arithmetic.commutes_on_span A (fun _ hg => (commute_point hB' hrat h hg).eq)
      (lie_subset_submodule (Submodule.subset_span (R := ℂ)) hy)
  apply hB.centralizer_projection hJ hn
  rw [D.E.adjoint_mulVec]
  apply D.adjointMap_injective ℂ
  rw [D.adjointCoordinates.bracket, hc, sub_self, map_zero]

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-! ## Linear maps between polarized ternary summands of two fibers -/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Coordinates AffineLine PlaneVariation Matrix Set
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {z : Space P}
    {D : V.MonodromySplit (smooth P) z} {x y : Space P} {J K : LieIdeal ℂ (D.movingLie ℂ)}
    {B C : Block D.s}
local notation "W" => D.moving.variation
local notation "a" => D.moving.variation.label
local notation "H" => D.moving.variation.H x x

theorem Supported.point_frame (hB : Supported D J B) (hJ : IsAtom J) (x : Space P) :
    ∃ b F, Shape b ∧ Polarized 0 b B.Q F ∧ WeightZeroMap B.proj.q a ((W).H x x) b F ∧
      WeightZeroMap B.proj.sectionMap b F a ((W).H x x) := by
  obtain ⟨_, b, F, _, hb, hf, _⟩ := hB.moving_germ hJ x
  unfold Block.atFrame at hf
  rw [line_coord] at hf
  exact ⟨b, F, hb, hf⟩

private theorem compose {r s t : ℕ} {p : Fin r → ℤ} {q : Fin s → ℤ} {u : Fin t → ℤ}
    {F : Mat r} {G : Mat s} {U : Mat t} {A : Matrix (Fin t) (Fin s) ℂ} {E : Matrix (Fin s) (Fin r) ℂ}
    (hA : WeightZeroMap A q G u U) (hE : WeightZeroMap E p F q G) :
    WeightZeroMap (A*E) p F u U := by
  intro y hy
  rw [Matrix.mul_assoc, hE y hy, ←Matrix.mul_assoc, hA y hy, Matrix.mul_assoc]

private theorem rational_image {r s : ℕ} (T : Matrix (Fin s) (Fin r) ℂ)
    (hT : ∀ σ : ℂ ≃+* ℂ, T.map σ = T) {v : Vec r} (hv : ∀ i, ∃ q : ℚ, (q:ℂ) = v i) :
    ∀ i, ∃ q : ℚ, (q:ℂ) = T.mulVec v i := by
  intro i
  apply rational_of_fixed
  intro σ
  have he : σ ∘ v = v := by
    funext k
    obtain ⟨q, hq⟩ := hv k
    simp only [Function.comp_apply, ←hq, map_ratCast]
  change σ.toRingHom (T.mulVec v i) = _
  rw [σ.toRingHom.map_mulVec, show T.map σ.toRingHom = T from hT σ]
  exact congrFun (congrArg T.mulVec he) i

local notation "G'" => D.moving.variation.H y y
variable {A X Y : Mat D.s} {b : Fin 3 → ℤ} {F : Mat 3}

theorem rational_axis_component (hrA : ∀ σ : ℂ ≃+* ℂ, A.map σ = A)
    (hA : WeightZeroMap A a H a G')
    (fixes : ∀ v : Vec D.s, (∀ i, ∃ q : ℚ, (q:ℂ) = v i) → v ∈ piece a H 0 → X.mulVec v = v)
    (fixes' : ∀ v : Vec D.s, (∀ i, ∃ q : ℚ, (q:ℂ) = v i) → v ∈ piece a G' 0 → Y.mulVec v = v)
    (hf : Polarized 0 b B.Q F) (he : WeightZeroMap B.proj.sectionMap b F a H)
    {v : Vec 3} (hv : ∀ i, ∃ q : ℚ, (q:ℂ) = v i) (ht : v ∈ piece b F 0)
    {u : Vec D.s} (hu : ∃ c : ℂ, B.proj.q.mulVec u = c • v) :
    (Y * A * (B.proj.sectionMap * B.proj.q)).mulVec u =
      (A * X * (B.proj.sectionMap * B.proj.q)).mulVec u := by
  have hd := ((W).polarized x x ((W).covers x)).basis
  let w := B.proj.sectionMap.mulVec v
  have hr : ∀ i, ∃ q : ℚ, (q:ℂ) = w i := rational_image _ B.proj.rational_section hv
  have hh : w ∈ piece a H 0 := he.maps_piece hf.basis hd 0 ht
  have h₀ := fixes w hr hh
  have h₁ := fixes' _ (rational_image _ hrA hr) (hA.maps_piece hd ((W).polarized y y ((W).covers y)).basis 0 hh)
  obtain ⟨c, hc⟩ := hu
  simp only [←mulVec_mulVec, hc, mulVec_smul]
  change c • Y.mulVec (A.mulVec w) = c • A.mulVec (X.mulVec w)
  rw [h₁, h₀]

variable {d : Fin 3 → ℤ} {G : Mat 3}

theorem intertwines_component (hrA : ∀ σ : ℂ ≃+* ℂ, A.map σ = A)
    (hA : WeightZeroMap A a H a G')
    (hs : ∀ R : RationalChange 3, Cross.Similarity B.Q C.Q R →
      WeightZeroMap (BetweenBlocks.insert B C R.l) a H a G' → Y * BetweenBlocks.insert B C R.l = BetweenBlocks.insert B C R.l * X)
    (hb : WeightZeroMap B.proj.q a H b F) (hb' : WeightZeroMap B.proj.sectionMap b F a H)
    (hc : WeightZeroMap C.proj.q a G' d G) (hc' : WeightZeroMap C.proj.sectionMap d G a G')
    (hF : Polarized 0 b B.Q F) (hG : Polarized 0 d C.Q G) (hshape : Shape b)
    (hn : ∀ v ∈ piece b F 0, (∀ i, ∃ q : ℚ, (q:ℂ) = v i) → v = 0) :
    Y * ((C.proj.sectionMap * C.proj.q) * A * (B.proj.sectionMap * B.proj.q)) =
      ((C.proj.sectionMap * C.proj.q) * A * (B.proj.sectionMap * B.proj.q)) * X := by
  let T := BetweenBlocks.restrict B C A
  have hw : WeightZeroMap T b F d G := compose (compose hc hA) hb'
  have hr (σ : ℂ ≃+* ℂ) : T.map σ = T := by
    simp only [T, BetweenBlocks.restrict, Matrix.map_mul, C.proj.rational_q, hrA, B.proj.rational_section]
  have ht : Y * BetweenBlocks.insert B C T = BetweenBlocks.insert B C T * X := by
    rcases Cross.zero_or_similarity hF hG hshape hn (fun i j => rational_of_fixed fun σ => congrFun (congrFun (hr σ) i) j) hw with hz|⟨R, hR, hs'⟩
    · rw [hz, BetweenBlocks.insert, Matrix.mul_zero, Matrix.zero_mul]
      rw [mul_zero, zero_mul]
    rw [←hR] at hw ⊢
    exact hs R hs' (compose (compose hc' hw) hb)
  simpa only [BetweenBlocks.insert, T, BetweenBlocks.restrict, Matrix.mul_assoc] using ht

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-! ## Similitudes and rational Hodge vectors suffice on the point Lie algebra -/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Coordinates AffineLine PlaneVariation Matrix Set
noncomputable section
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {z : Space P}
    {D : V.MonodromySplit (smooth P) z} {x y : Space P} {A X Y : Mat D.s}
local notation "W" => D.moving.variation
local notation "a" => D.moving.variation.label
local notation "H" => D.moving.variation.H x x
local notation "G" => D.moving.variation.H y y

/-- This comparison is restricted to the Lie subspace of the source fiber.
A rational middle vector need not determine the action on its orthogonal plane. -/
theorem intertwines_on_point (hT : TernaryIdeals D)
    (hrA : ∀ σ : ℂ ≃+* ℂ, A.map σ = A) (hA : WeightZeroMap A a H a G)
    (fixes : ∀ v : Vec D.s, (∀ i, ∃ q : ℚ, (q:ℂ) = v i) → v ∈ piece a H 0 → X.mulVec v = v)
    (fixes' : ∀ v : Vec D.s, (∀ i, ∃ q : ℚ, (q:ℂ) = v i) → v ∈ piece a G 0 → Y.mulVec v = v)
    (hx : ∀ J B, IsAtom J → Supported D J B → Commute X (B.proj.sectionMap * B.proj.q))
    (he : ∀ J J' B C, IsAtom J → Supported D J B → IsAtom J' → Supported D J' C →
      ∀ R : RationalChange 3, Cross.Similarity B.Q C.Q R →
      WeightZeroMap (BetweenBlocks.insert B C R.l) a H a G →
      Y * BetweenBlocks.insert B C R.l = BetweenBlocks.insert B C R.l * X)
    {u : Vec D.s} (hu : u ∈ pointCoordinates D x) :
    Y.mulVec (A.mulVec u) = A.mulVec (X.mulVec u) := by
  classical
  obtain ⟨n, L, hL⟩ := exists_ternary_blocks D hT
  let E (i : Fin n) := (L.part i).proj.sectionMap * (L.part i).proj.q
  have ht : ∑ i, E i = 1 := L.total
  have hi (i : Fin n) : (Y*A*E i).mulVec u = (A*X*E i).mulVec u := by
    obtain ⟨J, hJ, hB⟩ := hL i
    obtain ⟨b, F, hs, hF, hb, hb'⟩ := hB.point_frame hJ x
    by_cases h : ∀ v ∈ piece b F 0, (∀ i, ∃ q : ℚ, (q:ℂ) = v i) → v = 0
    · have hk (k : Fin n) : Y*(E k*A*E i) = E k*A*E i*X := by
        obtain ⟨K, hK, hC⟩ := hL k
        obtain ⟨c, F', _, hF', hc, hc'⟩ := hC.point_frame hK y
        exact intertwines_component hrA hA (he _ _ _ _ hJ hB hK hC) hb hb' hc hc' hF hF' hs h
      have hh := Finset.sum_congr rfl (fun k (_ : k ∈ Finset.univ) => hk k)
      simp only [←Finset.mul_sum, ←Finset.sum_mul, ht, one_mul] at hh
      have hp : X*E i = E i*X := (hx _ _ hJ hB).eq
      rw [mul_assoc, hh, mul_assoc A, mul_assoc A, hp]
    · push Not at h
      obtain ⟨v, hv, hr, hn⟩ := h
      have hq := hb'.maps_piece hF.basis ((W).polarized x x ((W).covers x)).basis 0 hv
      exact rational_axis_component hrA hA fixes fixes' hF hb' hr hv (hB.cm_projection hJ hn hr hq hu)
  have hsum := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hi i)
  simpa only [←sum_mulVec, ←Finset.mul_sum, ht, mul_one, mulVec_mulVec] using hsum

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-! The joint point Lie algebra in the direct sum of the two adjoint fibers. -/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Coordinates AffineLine PlaneVariation Matrix GradingProjector Set HodgeSum
open private blockLinear from ZilberPink.ComparisonAdjointDerivative
noncomputable section
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {z : Space P}
    (D : V.MonodromySplit (smooth P) z) (x y : Space P)
local notation "W" => D.moving.variation
local notation "J" => D.E.adjointMap ℂ
local notation "L" => D.moving.variation.frozenPair x

def pairAdjoint : Vec (D.s + D.s) →ₗ[ℂ] Mat (D.s + D.s) :=
  blockLinear.comp (((J).comp (LinearMap.funLeft ℂ ℂ (Fin.castAdd D.s))).prod
    ((J).comp (LinearMap.funLeft ℂ ℂ (Fin.natAdd D.s))))

def pairCoordinates : Submodule ℂ (Vec (D.s + D.s)) := ((L).pointLieSpace y).comap (pairAdjoint D)

private theorem conjugate {X Y : Mat D.s} (hX : X ∈ D.E.bracketGroup) (hY : Y ∈ D.E.bracketGroup)
    (v : Vec (D.s + D.s)) :
    pairAdjoint D ((block X Y).mulVec v) = block X Y * pairAdjoint D v * (block X Y)⁻¹ := by
  change block ((J) (left _)) ((J) (right _)) = block X Y * block ((J) (left v)) ((J) (right v)) * _
  rw [left_mulVec, right_mulVec, GroupRigidity.adjoint_conjugate D.E hX, GroupRigidity.adjoint_conjugate D.E hY,
    block_inv hX.1 hY.1, block_mul, block_mul]

private theorem projects {T : Mat (D.s + D.s)} (hT : T ∈ (L).pointLieSpace y) :
    (projLeft D.s D.s).l T ∈ (W).pointLieSpace x ∧ (projRight D.s D.s).l T ∈ (W).pointLieSpace y := by
  let U := (W).pullback ((model P).regular_const (model P) x)
  have hp : (L).ChartQuotient U y y (projLeft D.s D.s) y :=
    ⟨(L).covers y, U.covers y, U.directSum_compatible_left W rfl ((L).covers y)⟩
  have hq : (L).ChartQuotient W y y (projRight D.s D.s) y :=
    ⟨(L).covers y, (W).covers y, U.directSum_compatible_right W rfl ((L).covers y)⟩
  obtain ⟨_, _, he, _⟩ := hp.projection rfl
  obtain ⟨_, _, hf, _⟩ := hq.projection rfl
  change ((L).pointLieSpace y).map _ = (W).pointLieSpace x at he
  change ((L).pointLieSpace y).map _ = (W).pointLieSpace y at hf
  rw [←he, ←hf]
  exact ⟨⟨_, hT, rfl⟩, ⟨_, hT, rfl⟩⟩

theorem pairCoordinates_parts {v : Vec (D.s + D.s)} (hv : v ∈ pairCoordinates D x y) :
    left v ∈ pointCoordinates D x ∧ right v ∈ pointCoordinates D y := by
  change block ((J) (left v)) ((J) (right v)) ∈ (L).pointLieSpace y at hv
  have h := projects D x y hv
  rw [(projLeft _ _).l_eq (project_left _ _), (projRight _ _).l_eq (project_right _ _)] at h
  exact h

private theorem pairCoordinates_defined : Defined (pairCoordinates D x y) := by
  intro σ v hv
  have he (w : Vec D.s) : (J) (σ ∘ w) = ((J) w).map σ.toRingHom := by
    let T := D.E.structureMatrix.map (Int.castRingHom ℂ)
    have ht : T.map σ.toRingHom = T := by ext; simp [T]
    have hm : T.mulVec (σ ∘ w) = σ ∘ T.mulVec w := by
      funext k
      change _ = σ.toRingHom (T.mulVec w k)
      rw [σ.toRingHom.map_mulVec, ht]
      rfl
    change EndHodge.unpack (T.mulVec (σ ∘ w)) = _
    rw [hm]
    rfl
  change block ((J) (σ ∘ left v)) ((J) (σ ∘ right v)) ∈ (L).pointLieSpace y
  rw [he, he, ←block_map]
  exact GradingLie.rational_lie _ σ _ hv

theorem pairCoordinates_projector :
    ∃ A : Projector ((L).Q y) (pairCoordinates D x y),
      WeightZeroMap A.val (L).label ((L).H y y) (L).label ((L).H y y) := by
  have hb := (L).polarized y y ((L).covers y)
  obtain ⟨A, h⟩ := exists_projector hb (pairCoordinates D x y) (pairCoordinates_defined D x y) (by
    intro t ht v hv
    let T := torusOperator 0 (L).label ((L).H y y) t
    have he : T = block (torusOperator 0 D.moving.label (D.moving.H x x) t)
        (torusOperator 0 D.moving.label (D.moving.H y y) t) :=
      torus_block _ _ _ ((W).polarized x x ((W).covers x)).basis ((W).polarized y y ((W).covers y)).basis t
    change pairAdjoint D (T.mulVec v) ∈ (L).pointLieSpace y
    rw [he, conjugate D (torus_bracket D ((W).covers x) ht) (torus_bracket D ((W).covers y) ht), ←he]
    have hg := rational_pointGroup 0 (L).label ((L).H y y) hb.basis
    have hn := GradingLie.point_normalizes hb.basis (GradingLie.rational_lie hg) (GradingLie.closed_lie hg)
      (grade_mem_lie 0 (L).label ((L).H y y) hb.basis)
    exact (hn (torus_le_pointGroup _ _ _ (torusOperator_mem _ _ _ hb.basis ht))).2 _ hv)
  exact ⟨A, h⟩

theorem pair_normalizer_of_coordinates {X Y : Mat D.s} (hX : X ∈ D.E.bracketGroup) (hY : Y ∈ D.E.bracketGroup)
    (h : MapsTo (block X Y).mulVec (pairCoordinates D x y) (pairCoordinates D x y)) :
    block X Y ∈ normalizer ((L).pointLieSpace y) := by
  refine ⟨by rw [block_det]; exact mul_ne_zero hX.1 hY.1, fun T hT => ?_⟩
  obtain ⟨hx, hy⟩ := projects D x y hT
  obtain ⟨u, hu⟩ := D.moving_point_inner (A:=LineProduct.base P) x hx
  obtain ⟨v, hv⟩ := D.moving_point_inner (A:=LineProduct.base P) y hy
  have he : T = pairAdjoint D (Fin.append u v) := by
    change T = block ((J) (left (Fin.append u v))) ((J) (right (Fin.append u v)))
    rw [left_append, right_append, hu, hv]
    exact ((W).pullback ((model P).regular_const (model P) x)).directSum_lie_block W rfl y hT
  rw [he, ←conjugate D hX hY]
  exact h (show pairAdjoint D (Fin.append u v) ∈ (L).pointLieSpace y from he ▸ hT)

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-! Each of the four components of the joint Lie projector is a rational
Hodge map. Equivariance only on the point Lie space of its source suffices. -/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Matrix Coordinates AffineLine HodgeSum
noncomputable section

variable {s : ℕ}

private def slot (b : Bool) : Fin s → Fin (s+s) := cond b (Fin.natAdd s) (Fin.castAdd s)
private def part (A : Mat (s+s)) (i j : Bool) := A.submatrix (slot i) (slot j)

private theorem part_commutes {A : Mat (s+s)} {U V : Mat s}
    (h : A * block U V = block U V * A) (i j : Bool) :
    part A i j * cond j V U = cond i V U * part A i j := by
  ext l m
  have he := congrFun (congrFun h (slot i l)) (slot j m)
  cases i <;> cases j <;>
    simpa [-Fin.natAdd_eq_addNat, mul_apply, Fin.sum_univ_add, part, slot] using he

private theorem left_action (A : Mat (s+s)) (v : Vec (s+s)) :
    left (A.mulVec v) = (part A false false).mulVec (left v) + (part A false true).mulVec (right v) := by
  ext i
  exact Fin.sum_univ_add _

private theorem right_action (A : Mat (s+s)) (v : Vec (s+s)) :
    right (A.mulVec v) = (part A true false).mulVec (left v) + (part A true true).mulVec (right v) := by
  ext i
  exact Fin.sum_univ_add _

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {z : Space P}
    (D : V.MonodromySplit (smooth P) z) (x y : Space P)
local notation "W" => D.moving.variation

def PointIntertwines (X Y : Mat D.s) : Prop :=
  ∀ {A : Mat D.s}, (∀ σ : ℂ ≃+* ℂ, A.map σ = A) →
    WeightZeroMap A (W).label ((W).H x x) (W).label ((W).H y y) →
    ∀ {v}, v ∈ pointCoordinates D x → Y.mulVec (A.mulVec v) = A.mulVec (X.mulVec v)

theorem pair_normalizer {X Y : Mat D.s} (hX : X ∈ D.E.bracketGroup) (hY : Y ∈ D.E.bracketGroup)
    (hxx : PointIntertwines D x x X X) (hxy : PointIntertwines D x y X Y)
    (hyx : PointIntertwines D y x Y X) (hyy : PointIntertwines D y y Y Y) :
    block X Y ∈ normalizer (((W).frozenPair x).pointLieSpace y) := by
  apply pair_normalizer_of_coordinates D x y hX hY
  obtain ⟨A, hA⟩ := pairCoordinates_projector D x y
  have hr (i j) (σ : ℂ ≃+* ℂ) : (part A.val i j).map σ = part A.val i j :=
    congrArg (fun T => part T i j) (A.rational σ)
  let H := fun i => cond i ((W).H y y) ((W).H x x)
  have hm (i j) : WeightZeroMap (part A.val i j) (W).label (H j) (W).label (H i) := by
    intro t ht
    have he := hA t ht
    let T := fun B => torusOperator 0 (W).label B t
    have eq : torusOperator 0 ((W).frozenPair x).label (((W).frozenPair x).H y y) t =
        block (T ((W).H x x)) (T ((W).H y y)) :=
      torus_block _ _ _ ((W).polarized x x ((W).covers x)).basis ((W).polarized y y ((W).covers y)).basis t
    rw [eq] at he
    have hh := part_commutes he i j
    cases i <;> cases j <;> exact hh
  intro v hv
  obtain ⟨hl, hr'⟩ := pairCoordinates_parts D x y hv
  have h : (block X Y).mulVec (A.val.mulVec v) = A.val.mulVec ((block X Y).mulVec v) := by
    apply HodgeSum.ext_vec
    · rw [left_mulVec, left_action, left_action, mulVec_add, left_mulVec, right_mulVec,
        hxx (hr false false) (hm false false) hl, hyx (hr false true) (hm false true) hr']
    rw [right_mulVec, right_action, right_action, mulVec_add, left_mulVec, right_mulVec,
      hxy (hr true false) (hm true false) hl, hyy (hr true true) (hm true true) hr']
  rw [A.fixes v hv] at h
  rw [h]
  exact A.lands _

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
