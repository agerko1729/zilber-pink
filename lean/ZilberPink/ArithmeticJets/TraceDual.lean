import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Bounds for an algebra of functions on finitely many branches
-/

namespace ZilberPink.UniversalNorm

variable {I K : Type} [Fintype I] [CommRing K]

/-- The diagonal consists of elements with the same value on each branch.
A trace test recovers the norm up to a factor of `B`. -/
structure Bounds (A : Subring (I → K)) (β : A → ℝ) (B : ℝ) where
  zero : β 0 = 0
  pos : ∀ x : A, x ≠ 0 → 0 < β x
  neg : ∀ x, β (-x) = β x
  fixed_mul : ∀ x y : A, (∀ i j, x.val i = x.val j) → β (x*y) = β x * β y
  mul : ∀ x y, β (x*y) ≤ β x * β y
  add : ∀ x y, β (x+y) ≤ max (β x) (β y)
  trace : A → A
  trace_apply : ∀ f i, (trace f).val i = ∑ j, f.val j
  trace_le : ∀ f, β (trace f) ≤ β f
  detect : ∀ f : A, f ≠ 0 → ∃ g : A, g ≠ 0 ∧ β f * β g ≤ B * β (trace (f*g))

/-- A basis and its scaled trace dual. Multiplication on the dual
uses the transpose of the coefficient matrix for the basis. -/
structure BasisBounds (A : Subring (I → K)) (β : A → ℝ) (C : ℝ) where
  e : I → A
  s : I → A
  δ : A
  diag : ∀ i j, δ.val i = δ.val j
  pos : 0 < β δ
  epos : ∀ i, 0 < β (e i)
  dual : ∀ i, β (e i) * β (s i) ≤ C * β δ
  unit : ∑ i, e i * s i = δ
  coeff : A → I → I → A
  invariant : ∀ f i j k l, (coeff f i j).val k = (coeff f i j).val l
  bound : ∀ f i j, β (coeff f i j) ≤ β f * β (e i) * β (s j)
  primal : ∀ f i, ∑ j, coeff f i j * e j = δ * f * e i
  adjoint : ∀ f j, ∑ i, coeff f i j * s i = δ * f * s j

variable {A : Subring (I → K)} {β : A → ℝ} {B : ℝ} (T : Bounds A β B)

include T in
theorem Bounds.nonneg (f : A) : 0 ≤ β f := by
  by_cases h : f = 0
  · rw [h,T.zero]
  exact (T.pos f h).le

include T in
theorem Bounds.sum {J : Type} (s : Finset J) (f : J → A) {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ i ∈ s, β (f i) ≤ r) : β (∑ i ∈ s, f i) ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty,T.zero] using hr
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (T.add ..).trans (max_le (h i (Finset.mem_insert_self ..))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj))))

end ZilberPink.UniversalNorm

/-!
## A scaled trace dual with bounded norm

The determinant of the trace Gram matrix is a square on every
branch. The adjugate leaves all coefficients in the original ring.
-/

namespace ZilberPink.UniversalNorm.Bounds
open Matrix
noncomputable section
variable {I K : Type} [Fintype I] [DecidableEq I] [CommRing K]
    {A : Subring (I → K)} {β : A → ℝ} {B C : ℝ} (T : Bounds A β B)

private def value (i : I) : A →+* K := (Pi.evalRingHom (fun _ : I => K) i).comp A.subtype
private def rows (e : I → A) : Matrix I I K := of fun i j => value j (e i)
private def gram (e f : I → A) : Matrix I I A := of fun i j => T.trace (e i * f j)

private theorem gram_map (e f : I → A) (k : I) :
    (value k).mapMatrix (T.gram e f) = rows e * (rows f)ᵀ :=
  Matrix.ext fun i j => T.trace_apply (e i * f j) k

private theorem gram_det (e f : I → A) (k : I) :
    value k (T.gram e f).det = (rows e).det * (rows f).det := by
  rw [RingHom.map_det,T.gram_map,det_mul,det_transpose]

private theorem diagonal (e f : I → A) (k l : I) :
    (T.gram e f).det.val k = (T.gram e f).det.val l :=
  (T.gram_det e f k).trans (T.gram_det e f l).symm

private theorem cross (e f : I → A) :
    β (T.gram e f).det ^ 2 = β (T.gram e e).det * β (T.gram f f).det := by
  rw [pow_two,← T.fixed_mul _ _ (T.diagonal e f),← T.fixed_mul _ _ (T.diagonal e e)]
  congr 1
  apply Subtype.ext
  funext k
  change value k ((T.gram e f).det * (T.gram e f).det) = value k ((T.gram e e).det * (T.gram f f).det)
  rw [map_mul,map_mul,T.gram_det,T.gram_det,T.gram_det]
  ac_rfl

private def scaled (e : I → A) : I → A := (T.gram e e).adjugate.mulVec e

private theorem scaled_rows (e : I → A) :
    rows (T.scaled e) = (rows e * (rows e)ᵀ).adjugate * rows e := by
  apply Matrix.ext
  intro i j
  change value j (∑ k, (T.gram e e).adjugate i k * e k) = _
  simp only [map_sum,map_mul]
  change ((value j).mapMatrix (T.gram e e).adjugate * rows e) i j = _
  rw [RingHom.map_adjugate,T.gram_map]

private theorem kernel (e : I → A) (k l : I) :
    ∑ i, value k (e i) * value l (T.scaled e i) =
      if k = l then value k (T.gram e e).det else 0 := by
  change ((rows e)ᵀ * rows (T.scaled e)) k l = _
  rw [T.scaled_rows,adjugate_mul_distrib,mul_assoc,← mul_assoc,mul_adjugate,adjugate_mul,
    smul_mul_assoc,mul_smul_comm,one_mul,smul_smul,det_transpose,T.gram_det]
  simp only [Matrix.smul_apply,one_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]

private theorem expand (e s : I → A) (δ : A)
    (h : ∀ k l, ∑ i, value k (e i) * value l (s i) = if k = l then value k δ else 0)
    (f : A) : ∑ i, T.trace (f * s i) * e i = δ * f := by
  apply Subtype.ext
  funext k
  change value k (∑ i, T.trace (f * s i) * e i) = value k (δ * f)
  have ht (i : I) : value k (T.trace (f * s i)) = ∑ l, value l f * value l (s i) :=
    T.trace_apply _ k
  simp only [map_sum,map_mul,ht,Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [show ∀ i l, value l f * value l (s i) * value k (e i) =
    (value k (e i) * value l (s i)) * value l f from fun _ _ => by ac_rfl]
  simp [← Finset.sum_mul,h,ite_mul]

private theorem cramer (e : I → A) (i : I) (f : A) :
    T.trace (T.scaled e i * f) = (T.gram e (Function.update e i f)).det := by
  have he : T.gram e (Function.update e i f) =
      (T.gram e e).updateCol i (fun j => T.trace (e j * f)) := by
    apply Matrix.ext
    intro j k
    by_cases hk : k = i <;> simp [gram,updateCol,hk]
  rw [he,← cramer_apply,cramer_eq_adjugate_mulVec]
  apply Subtype.ext
  funext k
  change _ = value k (∑ j, (T.gram e e).adjugate i j * T.trace (e j * f))
  rw [T.trace_apply,map_sum]
  have ht (j : I) : value k (T.trace (e j * f)) = ∑ l, value l (e j) * value l f :=
    T.trace_apply _ k
  simp only [map_mul,ht,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro l _
  change rows (T.scaled e) i l * value l f = ((value k).mapMatrix (T.gram e e).adjugate * rows e) i l * value l f
  rw [T.scaled_rows,RingHom.map_adjugate,T.gram_map]

variable [Nonempty I] [IsDomain K]

omit [DecidableEq I] in
include T in
private theorem product (f : I → A) : β (∏ i, f i) ≤ ∏ i, β (f i) := by
  classical
  have h1 : β 1 = 1 := by
    have hp := T.pos 1 one_ne_zero
    have h := T.fixed_mul 1 1 (fun _ _ => rfl)
    rw [one_mul] at h
    nlinarith
  suffices ∀ s : Finset I, β (∏ i ∈ s, f i) ≤ ∏ i ∈ s, β (f i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using h1.le
  | insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (T.mul ..).trans (mul_le_mul_of_nonneg_left ih (T.nonneg _))

private def size (β : A → ℝ) (e : I → A) := ∏ i, β (e i)

private theorem gram_bound (e : I → A) : β (T.gram e e).det ≤ size β e ^ 2 := by
  rw [det_apply]
  apply T.sum _ _ (sq_nonneg _)
  intro σ _
  have sign (x : A) : β (Equiv.Perm.sign σ • x) = β x := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> simp [h,Units.smul_def,T.neg]
  rw [sign]
  calc
    _ ≤ ∏ i, β (T.gram e e (σ i) i) := T.product _
    _ ≤ ∏ i, β (e (σ i)) * β (e i) :=
      Finset.prod_le_prod (fun i _ => T.nonneg _) (fun i _ => (T.trace_le _).trans (T.mul ..))
    _ = _ := by rw [Finset.prod_mul_distrib,Equiv.prod_comp σ (fun i => β (e i)),pow_two]; rfl

private theorem size_pos {e : I → A} (h : 0 < β (T.gram e e).det) : 0 < size β e := by
  have hn : 0 ≤ size β e := Finset.prod_nonneg fun i _ => T.nonneg _
  exact hn.lt_of_ne fun he => by simpa [←he] using h.trans_le (T.gram_bound e)

/-- Approach the supremum of the normalized trace discriminant.
Attainment and completeness of the coefficient ring are unnecessary. -/
private theorem near_max {R : ℝ} (hR : 1 < R)
    (he : ∃ e : I → A, (rows e).det ≠ 0) :
    ∃ e : I → A, 0 < β (T.gram e e).det ∧ ∀ f : I → A,
      β (T.gram f f).det * size β e ^ 2 ≤ R^2 * β (T.gram e e).det * size β f ^ 2 := by
  let ratio := fun e => β (T.gram e e).det / size β e ^ 2
  let M := sSup (Set.range ratio)
  have hb : BddAbove (Set.range ratio) := by
    refine ⟨1,?_⟩
    rintro _ ⟨e,rfl⟩
    by_cases h : size β e = 0
    · simp [ratio,h]
    exact (div_le_one₀ (sq_pos_of_ne_zero h)).mpr (T.gram_bound e)
  have hu (e) : ratio e ≤ M := le_csSup hb ⟨e,rfl⟩
  obtain ⟨b,hb'⟩ := he
  have hd : 0 < β (T.gram b b).det := T.pos _ (by
    intro hh
    have := T.gram_det b b (Classical.arbitrary I)
    rw [hh,map_zero] at this
    exact mul_ne_zero hb' hb' this.symm)
  have hm : 0 < M := (div_pos hd (sq_pos_of_pos (T.size_pos hd))).trans_le (hu b)
  have hr : 1 < R^2 := one_lt_pow₀ hR (by decide)
  obtain ⟨_,⟨e,rfl⟩,he⟩ := exists_lt_of_lt_csSup (Set.range_nonempty ratio) (div_lt_self hm hr)
  have hp := (div_pos hm (zero_lt_one.trans hr)).trans he
  have hδ : 0 < β (T.gram e e).det := (T.nonneg _).lt_of_ne fun h => by simp [ratio,←h] at hp
  refine ⟨e,hδ,fun f => ?_⟩
  by_cases h : size β f = 0
  · have hz := T.gram_bound f
    rw [h,zero_pow (by decide)] at hz ⊢
    rw [hz.antisymm (T.nonneg _),zero_mul,mul_zero]
  apply (div_le_div_iff₀ (sq_pos_of_ne_zero h) (sq_pos_of_pos (T.size_pos hδ))).mp
  rw [mul_div_assoc]
  exact (hu f).trans ((div_le_iff₀' (zero_lt_one.trans hr)).mp he.le)

omit [Nonempty I] [IsDomain K] in
private theorem size_update (e : I → A) (i : I) (f : A) :
    size β (Function.update e i f) * β (e i) = size β e * β f := by
  have ht (h : A) : size β (Function.update e i h) =
      β h * ∏ j ∈ Finset.univ \ {i}, β (e j) := by
    unfold size
    rw [show (fun j => β (Function.update e i h j)) =
      Function.update (fun j => β (e j)) i (β h) from Function.comp_update β e i h]
    exact Finset.prod_update_of_mem (Finset.mem_univ i) _ _
  have hu := ht (e i)
  rw [Function.update_eq_self] at hu
  rw [ht,hu]
  ac_rfl

private theorem choose_dual (hB : 0 < B) (hC : B < C) (he : ∃ e : I → A, (rows e).det ≠ 0) :
    ∃ e : I → A, 0 < β (T.gram e e).det ∧
      ∀ i, β (e i) * β (T.scaled e i) ≤ C * β (T.gram e e).det := by
  let R := C/B
  have hR : 1 < R := (one_lt_div hB).mpr hC
  obtain ⟨e,hd,hm⟩ := T.near_max hR he
  refine ⟨e,hd,fun i => ?_⟩
  by_cases hi : T.scaled e i = 0
  · rw [hi,T.zero,mul_zero]
    exact mul_nonneg (hB.trans hC).le hd.le
  obtain ⟨f,hf,ht⟩ := T.detect _ hi
  let u := Function.update e i f
  have hu : β (e i) * β (T.trace (T.scaled e i * f)) ≤ R * β (T.gram e e).det * β f := by
    rw [T.cramer]
    apply le_of_sq_le_sq _ (mul_nonneg (mul_nonneg (zero_lt_one.trans hR).le hd.le) (T.nonneg f))
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (T.size_pos hd))
    calc
      _ = (β (T.gram u u).det * size β e ^ 2) * (β (T.gram e e).det * β (e i)^2) := by
        rw [mul_pow,T.cross]
        unfold u
        ring
      _ ≤ (R^2 * β (T.gram e e).det * size β u ^ 2) * (β (T.gram e e).det * β (e i)^2) :=
        mul_le_mul_of_nonneg_right (hm u) (mul_nonneg hd.le (sq_nonneg _))
      _ = (R * β (T.gram e e).det)^2 * (size β u * β (e i))^2 := by ring
      _ = _ := by rw [show size β u * β (e i) = size β e * β f from size_update e i f]; ring
  apply le_of_mul_le_mul_right _ (T.pos f hf)
  calc
    _ ≤ β (e i) * (B * β (T.trace (T.scaled e i * f))) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left ht (T.nonneg _)
    _ ≤ B * (R * β (T.gram e e).det * β f) := by
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left hu hB.le
    _ = _ := by rw [← mul_assoc,← mul_assoc,show B*R = C from mul_div_cancel₀ C hB.ne']

include T in
/-- A branch matrix of nonzero determinant suffices. No completeness, field
extension or integral basis is needed. -/
theorem basis (hB : 0 < B) (hC : B < C)
    (he : ∃ e : I → A, (Matrix.of fun i j => (e i).val j).det ≠ 0) :
    Nonempty (BasisBounds A β C) := by
  obtain ⟨e,hd,hs⟩ := T.choose_dual hB hC he
  let δ := (T.gram e e).det
  let s := T.scaled e
  have hker (k l) : ∑ i, value k (s i) * value l (e i) = if k = l then value k δ else 0 := by
    simp_rw [show ∀ i, value k (s i) * value l (e i) = value l (e i) * value k (T.scaled e i)
      from fun _ => mul_comm ..]
    rw [T.kernel]
    by_cases h : k = l <;> simp [h,eq_comm,δ]
  refine ⟨⟨e,s,δ,T.diagonal e e,hd,?_,hs,?_,fun f i j => T.trace (f * e i * s j),?_,?_,?_,?_⟩⟩
  · intro i
    apply (T.nonneg _).lt_of_ne
    intro h
    exact (T.size_pos hd).ne' (Finset.prod_eq_zero (Finset.mem_univ i) h.symm)
  · apply Subtype.ext
    funext k
    change value k (∑ i, e i * s i) = value k δ
    simpa only [map_sum,map_mul,if_true] using T.kernel e k k
  · intro f i j k l
    rw [T.trace_apply,T.trace_apply]
  · intro f i j
    exact ((T.trace_le _).trans (T.mul ..)).trans
      (mul_le_mul_of_nonneg_right (T.mul ..) (T.nonneg _))
  · intro f i
    rw [mul_assoc]
    exact T.expand e s δ (T.kernel e) (f * e i)
  intro f j
  rw [mul_assoc]
  simpa only [mul_right_comm f (s j)] using T.expand s e δ hker (f * s j)

end
end ZilberPink.UniversalNorm.Bounds
