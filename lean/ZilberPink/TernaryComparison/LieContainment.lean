import ZilberPink.TernaryComparison.RationalRotations
import ZilberPink.OrbitLoss.Complement
import ZilberPink.PermutedSpinDefs
import ZilberPink.TernaryComparison.Sections
import ZilberPink.YAReduction
import ZilberPink.AZCosets
import ZilberPink.EllipticFactorGrade
import ZilberPink.SpinBiMap
import ZilberPink.PermutedSpinJoint
import ZilberPink.TensorMarkedDescent

/-!
# From Lie containment to membership in the point group

## Normalizers of point Lie algebras on ternary summands

A rational direction in the trace complement commutes with the
grading. On each ternary summand it is a scalar multiple of that
grading. Intertwiners force the scalars in any one square class
to coincide, while trace orthogonality forces their sum to vanish.
-/

namespace ZilberPink.Coordinates.TernaryComparison
open Matrix Set GradingProjector Fuchsian.SpinSquare
open private OrbitLoss.orthogonal OrbitLoss.orthogonal_stable OrbitLoss.rational_orthogonal
  OrbitLoss.point_nondegenerate from ZilberPink.OrbitLoss.Complement
noncomputable section
variable {r : ℕ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {F : Mat r}
  {G : Set (Mat r)}
local notation "φ" => algebraMap ℚ ℂ

private theorem point_lie_of_residual (hF : Polarized 0 a Q F) (hG : RationalGroup G)
    (hN : G ⊆ normalizer (lieSpace (rational_pointGroup 0 a F hF.basis)))
    (hpt : pointGroup 0 a F ⊆ G)
    (hr : ∀ X ∈ lieSpace hG, (∀ σ : ℂ ≃+* ℂ, X.map σ = X) →
      Commute (grade 0 a F) X → (X * grade 0 a F).trace = 0 → X = 0) :
    lieSpace hG ≤ lieSpace (rational_pointGroup 0 a F hF.basis) := by
  let H := rational_pointGroup 0 a F hF.basis
  let C := OrbitLoss.orthogonal (lieSpace hG) (lieSpace H)
  have hg := grade_mem_lie 0 a F hF.basis
  have hi := lieSpace_mono H hG hpt
  have hh := GradingLie.rational_lie H
  have hc := GradingLie.closed_lie H
  have hz : C ≤ ⊥ := by
    rw [← FixedSpan.span_fixed C (OrbitLoss.rational_orthogonal (GradingLie.rational_lie hG) hh)]
    refine Submodule.span_le.mpr ?_
    rintro X ⟨hx, hf⟩
    have hn := lie_normalizer_iff.mp (lieSpace_mono hG (rational_normalizer hh) hN hx.1) _ hg
    have ht := OrbitLoss.orthogonal_stable (GradingLie.closed_lie hG) hc hi _ hg _ hx
    have he := OrbitLoss.point_nondegenerate hF _ (by rw [← neg_sub]; exact (lieSpace H).neg_mem hn) ht.2
    exact hr X hx.1 hf (sub_eq_zero.mp he) (hx.2 _ hg)
  obtain ⟨P, _⟩ := exists_projector_lie hF hh hc hg
  intro X hx
  have hm := projectLie_mem hF P X
  have he : X - projectLie hF P X ∈ C := ⟨(lieSpace hG).sub_mem hx (hi hm), fun Y hy => by
    rw [sub_mul, trace_sub, projectLie_trace _ _ _ hy, sub_self]⟩
  exact (sub_eq_zero.mp (hz he)).symm ▸ hm

private theorem lie_commute {T X : Mat r} (hc : ∀ A ∈ G, Commute A T) (hx : X ∈ lie G) :
    Commute X T := by
  have he : G ⊆ ((GradeProjection.bracket T).ker : Set (Mat r)) :=
    fun A hA => sub_eq_zero.mpr (hc A hA).eq.symm
  exact (sub_eq_zero.mp (lie_subset_submodule he hx)).symm

private theorem respects {P : MTQuotient r 3} {X : Mat r}
    (hc : Commute X (P.sectionMap * P.q)) : P.Respects X := by
  unfold MTQuotient.Respects
  rw [P.l_apply, Matrix.mul_assoc, Matrix.mul_assoc, hc.eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    P.right_inv, Matrix.one_mul]

private theorem lifts {P : MTQuotient r 3} {X : Mat r}
    (hc : Commute X (P.sectionMap * P.q)) : X * P.sectionMap = P.sectionMap * P.l X := by
  rw [P.l_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← hc.eq, Matrix.mul_assoc, Matrix.mul_assoc,
    P.right_inv, Matrix.mul_one]

/-- Restrict infinitesimal isometries to a summand with the induced form. -/
theorem block_lie_skew (B : Permuted.Block r) (hG : RationalGroup G)
    (hi : ∀ A ∈ G, Commute A (B.proj.sectionMap * B.proj.q))
    (hQ : ∀ u v, pairing B.Q u v = pairing Q (B.proj.sectionMap.mulVec u) (B.proj.sectionMap.mulVec v))
    {X : Mat r} (hx : X ∈ lieSpace hG) (hk : X.transpose * Q.map φ = -(Q.map φ * X)) :
    (B.proj.l X).transpose * B.Q.map φ = -(B.Q.map φ * B.proj.l X) := by
  let T := B.proj.sectionMap
  have ht : X * T = T * B.proj.l X := lifts (lie_commute hi hx)
  have he : B.Q.map φ = T.transpose * Q.map φ * T := by
    ext i j
    have h := hQ (Pi.single i 1) (Pi.single j 1)
    rw [pairing_eq_dotProduct, pairing_eq_dotProduct, dotProduct_mulVec (T.mulVec _), vecMul_mulVec,
      ← dotProduct_mulVec, mulVec_mulVec] at h
    simpa only [single_one_dotProduct, mulVec_single_one, col_apply] using h
  rw [he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, ← ht, transpose_mul, Matrix.mul_assoc
    T.transpose X.transpose, hk, Matrix.mul_neg, Matrix.neg_mul, ← Matrix.mul_assoc, Matrix.mul_assoc,
    ht, ← Matrix.mul_assoc]

private theorem induced_commute (P Q : MTQuotient r 3) (U : Mat 3) {X : Mat r}
    (hc : Commute X (Q.sectionMap * U * P.q)) : Q.l X * U = U * P.l X := by
  have h := congrArg (fun M => Q.q * M * P.sectionMap) hc.eq
  simpa only [MTQuotient.l_apply, Matrix.mul_assoc, P.right_inv, Matrix.mul_one,
    ← Matrix.mul_assoc Q.q Q.sectionMap, Q.right_inv, Matrix.one_mul] using h

/-- The intertwiners are required only when a common nonzero scalar
makes both ternary gradings rational. The individual gradings can
have transcendental entries. -/
theorem point_lie_of_blocks (hF : Polarized 0 a Q F) {G : Set (Mat r)} (hG : RationalGroup G)
    (hN : G ⊆ normalizer (lieSpace (rational_pointGroup 0 a F hF.basis)))
    (hpt : pointGroup 0 a F ⊆ G)
    {I : Type} [Fintype I] (B : I → Permuted.Block r) (b : I → Fin 3 → ℤ) (D : I → Mat 3)
    (hp : ∀ i, Polarized 0 (b i) (B i).Q (D i)) (hs : ∀ i, Shape (b i))
    (ht : ∑ i, (B i).proj.sectionMap * (B i).proj.q = 1)
    (hg : ∀ i, (B i).proj.l (grade 0 a F) = grade 0 (b i) (D i))
    (hi : ∀ i, ∀ A ∈ G, Commute A ((B i).proj.sectionMap * (B i).proj.q))
    (hk : ∀ i, ∀ X ∈ lieSpace hG,
      ((B i).proj.l X).transpose * (B i).Q.map φ = -((B i).Q.map φ * (B i).proj.l X))
    (hm : ∀ i j (c : ℂ), c ≠ 0 →
      (∀ σ : ℂ ≃+* ℂ, (c • grade 0 (b i) (D i)).map σ = c • grade 0 (b i) (D i)) →
      (∀ σ : ℂ ≃+* ℂ, (c • grade 0 (b j) (D j)).map σ = c • grade 0 (b j) (D j)) →
      ∃ U : Mat 3, U.det ≠ 0 ∧ ∀ A ∈ G, Commute A ((B j).proj.sectionMap * U * (B i).proj.q)) :
    lieSpace hG ≤ lieSpace (rational_pointGroup 0 a F hF.basis) := by
  apply point_lie_of_residual hF hG hN hpt
  intro X hx hr hc hz
  let g := grade 0 a F
  let d := fun i => grade 0 (b i) (D i)
  let L := fun i => (B i).proj
  have hGg : g ∈ lieSpace hG :=
    lieSpace_mono (rational_pointGroup 0 a F hF.basis) hG hpt (grade_mem_lie 0 a F hF.basis)
  have hl (i) : (L i).Respects X := respects (lie_commute (hi i) hx)
  have hm' (i) : ∃ t : ℂ, (L i).l X = t • d i := by
    apply Rotation.skew_grade_multiple (hp i) (hs i) (hk i X hx)
    change d i * (L i).l X - (L i).l X * d i = 0
    have he := congrArg (L i).l hc.eq
    rw [(L i).l_mul (respects (lie_commute (hi i) hGg)), (L i).l_mul (hl i), hg] at he
    exact sub_eq_zero.mpr he
  choose u hu using hm'
  have hr' (i) (σ : ℂ ≃+* ℂ) : (u i • d i).map σ = u i • d i := by
    rw [← hu, MTQuotient.l_apply, Matrix.map_mul, Matrix.map_mul, hr,
      (L i).rational_q, (L i).rational_section]
  have hd (i) : (d i * d i).trace = 8 := ternary_grade_trace (hp i) (hs i)
  have hsq (i) (σ : ℂ ≃+* ℂ) : σ (u i)^2 = (u i)^2 := by
    have he : ((u i • d i) * (u i • d i)).trace = (u i)^2 * 8 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, hd, smul_eq_mul, pow_two]
    have h := congrArg σ he
    rw [AddMonoidHom.map_trace, Matrix.map_mul, hr', he, map_mul, map_pow, map_ofNat] at h
    exact mul_right_cancel₀ (by norm_num : (8 : ℂ) ≠ 0) h.symm
  have heq (i j) (hni : u i ≠ 0) (hnj : u j ≠ 0)
      (hfix : ∀ σ : ℂ ≃+* ℂ, σ (u i / u j) = u i / u j) : u i = u j := by
    have hrj (σ : ℂ ≃+* ℂ) : (u i • d j).map σ = u i • d j := by
      rw [← div_mul_cancel₀ (u i) hnj, ← smul_smul]
      exact Matrix.ext fun k l => (map_mul σ _ _).trans
        (congrArg₂ (· * ·) (hfix σ) (congrFun (congrFun (hr' j σ) k) l))
    obtain ⟨U, hU, h⟩ := hm i j _ hni (hr' i) hrj
    have he := induced_commute (L i) (L j) U (lie_commute h hx)
    have hf := induced_commute (L i) (L j) U (lie_commute h hGg)
    rw [hg, hg] at hf
    rw [hu, hu, Matrix.smul_mul, Matrix.mul_smul, hf] at he
    have hn : U * d i ≠ 0 := by
      intro h0
      have he : U⁻¹ * (U * d i) = U⁻¹ * 0 := congrArg (U⁻¹ * ·) h0
      rw [nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hU), mul_zero] at he
      have hh := hd i
      rw [he, zero_mul, trace_zero] at hh
      norm_num at hh
    exact smul_left_injective ℂ hn he.symm
  have hsum : ∑ i, u i = 0 := by
    have he (i) : ((L i).sectionMap * (L i).q * (X * g)).trace = u i * 8 := by
      rw [Matrix.mul_assoc, trace_mul_comm, ← MTQuotient.l_apply, (L i).l_mul (hl i), hg, hu,
        Matrix.smul_mul, trace_smul, hd, smul_eq_mul]
    have hh := Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => he i)
    rw [← trace_sum, ← Matrix.sum_mul, ht, one_mul, hz, ← Finset.sum_mul] at hh
    exact (mul_eq_zero.mp hh.symm).resolve_right (by norm_num)
  have hu' := vanishing_radicals u hsq heq hsum
  rw [← one_mul X, ← ht, Matrix.sum_mul]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Matrix.mul_assoc, hl i, hu, hu', zero_smul, Matrix.zero_mul, Matrix.mul_zero]

end
end ZilberPink.Coordinates.TernaryComparison

/-!
## Membership in rational matrix groups at dyadic level four

A line stable under a positive power is already stable under the
matrix. Apply the dyadic intertwining theorem to the matrix and
its transpose, with the outer product of the vector with itself.
Tensor line detectors then remove the finite coset ambiguity in
passing from Lie containment to membership in a rational subgroup.
-/

namespace ZilberPink.PrincipalLevel
open Matrix
noncomputable section
variable {i : Type} [Fintype i] [DecidableEq i] {K : Type} [Field K]

theorem line_of_power (f : ℤ_[2] →+* K) (hf : Function.Injective f)
    {A : Matrix i i ℤ_[2]} (hA : A.map (PadicInt.toZModPow 2) = 1)
    {n : ℕ} (hn : 0 < n) {v : i → K} (hv : v ≠ 0) {c : K}
    (hp : ((f.mapMatrix A)^n).mulVec v = c • v) :
    ∃ d : K, d ≠ 0 ∧ (f.mapMatrix A).mulVec v = d • v := by
  have ht : A.transpose.map (PadicInt.toZModPow 2) = 1 := by rw [transpose_map, hA, transpose_one]
  have hu := (isUnit_iff_isUnit_det _).mp (Trace.unit_of_red_identity ht)
  let T := vecMulVec v v
  have h : (f.mapMatrix A)^n * T = T * (f.mapMatrix A.transpose)^n := by
    change (f.mapMatrix A)^n * vecMulVec v v = vecMulVec v v * (f.mapMatrix A).transpose^n
    rw [← transpose_pow, mul_vecMulVec, vecMulVec_mul, vecMul_transpose, hp,
      smul_vecMulVec, vecMulVec_smul]
  have he := intertwines_of_power f hf hA ht (A.transpose.mul_nonsing_inv hu)
    (A.transpose.nonsing_inv_mul hu) hn h
  change f.mapMatrix A * vecMulVec v v = vecMulVec v v * (f.mapMatrix A).transpose at he
  rw [mul_vecMulVec, vecMulVec_mul, vecMul_transpose] at he
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  change v j ≠ 0 at hj
  let d := (f.mapMatrix A).mulVec v j / v j
  have hd : (f.mapMatrix A).mulVec v = d • v := by
    funext k
    change _ = _ / _ * v k
    rw [div_mul_eq_mul_div, eq_div_iff hj, mul_comm _ (v k)]
    exact congrFun (congrFun he k) j
  refine ⟨d, ?_, hd⟩
  intro hz
  apply hv
  apply mulVec_injective_of_isUnit ((Trace.unit_of_red_identity hA).map f.mapMatrix)
  rw [hd, hz, zero_smul, mulVec_zero]

end
end ZilberPink.PrincipalLevel

namespace ZilberPink.Coordinates.RationalGroup
open Tensor Matrix PrincipalLevel
noncomputable section
variable {r : ℕ} {G H : Set (Mat r)} (hG : RationalGroup G) (hH : RationalGroup H)

include hG hH in
private theorem exists_pow_of_lie (hl : lieSpace hG ≤ lieSpace hH) {X : Mat r} (hx : X ∈ G) :
    ∃ n : ℕ, 0 < n ∧ X^n ∈ H := by
  have hp (n : ℕ) : X^n ∈ G := by
    induction n with
    | zero => rw [pow_zero]; exact hG.one_mem
    | succ n ih => rw [pow_succ]; exact hG.mul_mem _ ih _ hx
  obtain ⟨k, hk⟩ := hG.exists_coset_bound hH hl
  let A (i : Fin k) := X^i.val
  have hu (i : Fin k) : (A i)⁻¹ * A i = 1 :=
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (hG.det_ne (hp i.val)))
  obtain ⟨i, j, hij, hi, hj⟩ := hk A (fun i => (A i)⁻¹) (fun i => hp i.val) hu
  have h (a b : Fin k) (hab : a < b) (he : (A a)⁻¹ * A b ∈ H) : ∃ n : ℕ, 0 < n ∧ X^n ∈ H := by
    refine ⟨b.val - a.val, Nat.sub_pos_of_lt hab, ?_⟩
    have ht : A b = A a * X^(b.val - a.val) := by
      unfold A
      rw [← pow_add, Nat.add_sub_of_le hab.le]
    rwa [ht, ← mul_assoc, hu, one_mul] at he
  exact (lt_or_gt_of_ne hij).elim (fun ha => h i j ha hi) (fun hb => h j i hb hj)

variable (f : ℤ_[2] →+* ℂ) (hf : Function.Injective f)
  {A : Matrix (Fin r) (Fin r) ℤ_[2]} (hA : A.map (PadicInt.toZModPow 2) = 1)

include hH hf hA in
theorem dyadic_mem_of_pow {n : ℕ} (hn : 0 < n) (hp : (f.mapMatrix A)^n ∈ H) :
    f.mapMatrix A ∈ H := by
  obtain ⟨D⟩ := exists_lineDetector hH
  obtain ⟨_, c, _, hc⟩ := (D.detects _).mp hp
  rw [rho_pow, ← tensorOver_complex, ← tensorOver_map] at hc
  obtain ⟨d, hd, he⟩ := line_of_power f hf (tensorOver_four D.m D.k hA) hn D.ne hc
  rw [tensorOver_map, tensorOver_complex] at he
  exact (D.detects _).mpr
    ⟨((isUnit_iff_isUnit_det _).mp ((Trace.unit_of_red_identity hA).map f.mapMatrix)).ne_zero, d, hd, he⟩

include hf hA in
/-- No weight assumption is needed on the target group. -/
theorem dyadic_mem_of_lie (hl : lieSpace hG ≤ lieSpace hH) (hm : f.mapMatrix A ∈ G) :
    f.mapMatrix A ∈ H := by
  obtain ⟨n, hn, hp⟩ := exists_pow_of_lie hG hH hl hm
  exact hH.dyadic_mem_of_pow f hf hA hn hp

/-- The same criterion applies to two marked sections acting on a direct sum. -/
theorem dyadic_block_mem_of_lie {s : ℕ} {G H : Set (Mat (r + s))} (hG : RationalGroup G) (hH : RationalGroup H)
    (f : ℤ_[2] →+* ℂ) (hf : Function.Injective f)
    {A : Matrix (Fin r) (Fin r) ℤ_[2]} {B : Matrix (Fin s) (Fin s) ℤ_[2]}
    (hA : A.map (PadicInt.toZModPow 2) = 1) (hB : B.map (PadicInt.toZModPow 2) = 1)
    (hl : lieSpace hG ≤ lieSpace hH) (hm : HodgeSum.block (f.mapMatrix A) (f.mapMatrix B) ∈ G) :
    HodgeSum.block (f.mapMatrix A) (f.mapMatrix B) ∈ H := by
  have h : (HodgeSum.block A B).map (PadicInt.toZModPow 2) = 1 := by
    rw [HodgeSum.block_map, hA, hB, HodgeSum.block_one]
  have he : f.mapMatrix (HodgeSum.block A B) = HodgeSum.block (f.mapMatrix A) (f.mapMatrix B) :=
    HodgeSum.block_map A B f
  rw [← he] at hm ⊢
  exact hG.dyadic_mem_of_lie hH f hf h hl hm

end
end ZilberPink.Coordinates.RationalGroup

/-!
## Ternary Hodge summands at a point

Only blocks whose gradings become rational after the same rescaling
need a rational similitude. The isometries normalizing the point
Lie algebra and respecting these Hodge maps give a rational group.
-/

namespace ZilberPink.Coordinates.TernaryComparison
open Matrix Set Fuchsian.SpinSquare Fuchsian.SpinSquare.Permuted
noncomputable section
variable {r : ℕ}

/-- Polarized ternary summands with rational sections and projections. -/
structure PolarizedBlocks (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (F : Mat r) (I : Type) [Fintype I] where
  part : I → Block r
  label : I → Fin 3 → ℤ
  frame : I → Mat 3
  polarized : ∀ i, Polarized 0 (label i) (part i).Q (frame i)
  shape : ∀ i, Shape (label i)
  total : ∑ i, (part i).proj.sectionMap * (part i).proj.q = 1
  form : ∀ i u v, pairing (part i).Q u v =
    pairing Q ((part i).proj.sectionMap.mulVec u) ((part i).proj.sectionMap.mulVec v)
  quotient : ∀ i, WeightZeroMap (part i).proj.q a F (label i) (frame i)
  inclusion : ∀ i, WeightZeroMap (part i).proj.sectionMap (label i) (frame i) a F

/-- A condition on the underlying rational forms, required only for
two gradings that become rational after multiplying by the same scalar. -/
def CompatibleGrades (Q Q' : Matrix (Fin 3) (Fin 3) ℚ) (A B : Mat 3) : Prop :=
  ∀ c : ℂ, c ≠ 0 → (∀ σ : ℂ ≃+* ℂ, (c • A).map σ = c • A) →
    (∀ σ : ℂ ≃+* ℂ, (c • B).map σ = c • B) → ∃ R, Cross.Similarity Q Q' R

namespace PolarizedBlocks
variable {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {F : Mat r} {I : Type} [Fintype I]
    (L : PolarizedBlocks a Q F I)

def Compatible : Prop := ∀ i j, CompatibleGrades (L.part i).Q (L.part j).Q
  (grade 0 (L.label i) (L.frame i)) (grade 0 (L.label j) (L.frame j))

def Equivariant (X : Mat r) : Prop :=
  ∀ i j (R : RationalChange 3), Cross.Similarity (L.part i).Q (L.part j).Q R →
    WeightZeroMap R.l (L.label i) (L.frame i) (L.label j) (L.frame j) →
    Commute X (BetweenBlocks.insert (L.part i) (L.part j) R.l)

theorem insert_hodge {i j : I} {U : Mat 3}
    (h : WeightZeroMap U (L.label i) (L.frame i) (L.label j) (L.frame j)) :
    WeightZeroMap (BetweenBlocks.insert (L.part i) (L.part j) U) a F a F := by
  intro z hz
  simp only [BetweenBlocks.insert, Matrix.mul_assoc, L.quotient i z hz]
  rw [← Matrix.mul_assoc U, h z hz, Matrix.mul_assoc, ← Matrix.mul_assoc, L.inclusion j z hz, Matrix.mul_assoc]

private theorem rational_equivariant :
    RationalGroup (frameClosure {X | L.Equivariant X}) := by
  apply RegularHom.rational_closure
  · exact fun _ _ _ _ _ => Commute.one_left _
  · exact fun _ hx _ hy i j R hR h => (hx i j R hR h).mul_left (hy i j R hR h)
  intro σ X hx i j R hR h
  have he := congrArg σ.toRingHom.mapMatrix (hx i j R hR h).eq
  rw [map_mul, map_mul] at he
  change X.map σ * (BetweenBlocks.insert _ _ _).map σ = (BetweenBlocks.insert _ _ _).map σ * X.map σ at he
  rwa [BetweenBlocks.rational] at he

private theorem equivariant_projection {X : Mat r} (h : L.Equivariant X) (i : I) :
    Commute X ((L.part i).proj.sectionMap * (L.part i).proj.q) := by
  have hs : Cross.Similarity (L.part i).Q (L.part i).Q 1 :=
    ⟨1, one_ne_zero, by simp [RationalChange.one_l]⟩
  have hm := h i i 1 hs (fun _ _ => by rw [RationalChange.one_l, one_mul, mul_one])
  simpa only [BetweenBlocks.insert, RationalChange.one_l, Matrix.mul_one] using hm

/-- A rational group containing the given isometry and with no
infinitesimal directions outside the point Lie algebra. -/
theorem envelope (hF : Polarized 0 a Q F) (hc : L.Compatible) {X : Mat r}
    (hX : X ∈ formIsometries Q) (hn : X ∈ normalizer (lieSpace (rational_pointGroup 0 a F hF.basis)))
    (he : L.Equivariant X) :
    ∃ (G : Set (Mat r)) (hG : RationalGroup G), X ∈ G ∧
      lieSpace hG ≤ lieSpace (rational_pointGroup 0 a F hF.basis) := by
  let P := rational_pointGroup 0 a F hF.basis
  let N := rational_normalizer (GradingLie.rational_lie P)
  let G := formIsometries Q ∩ (normalizer (lieSpace P) ∩ frameClosure {T | L.Equivariant T})
  have hG : RationalGroup G := (rational_formIsometries Q).inter (N.inter L.rational_equivariant)
  refine ⟨G, hG, ⟨hX, hn, hn.1, MatrixWords.subset_affine _ he⟩, ?_⟩
  have hp : pointGroup 0 a F ⊆ G := by
    intro Y hy
    have hn' := GradingLie.point_normalizes hF.basis (GradingLie.rational_lie P) (GradingLie.closed_lie P)
      (grade_mem_lie 0 a F hF.basis) hy
    exact ⟨hF.pointGroup_le_isometries rfl hy, hn', hn'.1, MatrixWords.subset_affine _ fun i j R _ h =>
      commute_point hF.basis (BetweenBlocks.rational _ _ R) (L.insert_hodge h) hy⟩
  have he' (Y) (hy : Y ∈ G) : L.Equivariant Y := by
    intro i j R hR h
    exact Arithmetic.commutes_on_span _ (s := {T | L.Equivariant T})
      (fun _ ht => ht i j R hR h) (MatrixWords.affine_mem_span hy.2.2.2)
  have hi (i) (A) (ha : A ∈ G) := L.equivariant_projection (he' A ha) i
  refine point_lie_of_blocks hF hG (fun _ h => h.2.1) hp L.part L.label L.frame L.polarized L.shape L.total
    (fun i => MTQuotient.Compatible.l_grade (L.quotient i)) hi ?_ ?_
  · exact fun i _ hx => block_lie_skew (L.part i) hG (hi i) (L.form i) hx
      (lie_formIsometries (lieSpace_mono hG (rational_formIsometries Q) inter_subset_left hx))
  intro i j c h0 hi' hj'
  obtain ⟨R, hR, h⟩ := Cross.similarity_of_grades (L.polarized i) (L.polarized j) (L.shape i) (L.shape j)
    (hc i j c h0 hi' hj') h0 hi' hj'
  exact ⟨R.l, R.det_left_ne_zero, fun Y hy => he' Y hy i j R hR h⟩

theorem dyadic_mem (hF : Polarized 0 a Q F) (hc : L.Compatible)
    (f : ℤ_[2] →+* ℂ) (hf : Function.Injective f) {A : Matrix (Fin r) (Fin r) ℤ_[2]}
    (hA : A.map (PadicInt.toZModPow 2) = 1)
    (hX : f.mapMatrix A ∈ formIsometries Q)
    (hn : f.mapMatrix A ∈ normalizer (lieSpace (rational_pointGroup 0 a F hF.basis)))
    (he : L.Equivariant (f.mapMatrix A)) : f.mapMatrix A ∈ pointGroup 0 a F := by
  obtain ⟨_, hG, hm, hl⟩ := L.envelope hF hc hX hn he
  exact hG.dyadic_mem_of_lie (rational_pointGroup 0 a F hF.basis) f hf hA hl hm

end PolarizedBlocks
end
end ZilberPink.Coordinates.TernaryComparison
