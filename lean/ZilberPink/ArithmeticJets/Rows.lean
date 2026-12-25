import ZilberPink.ThermalColumns
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import ZilberPink.FlagRank
import ZilberPink.ArithmeticJets.Transport
import ZilberPink.GramLeakBlockNorm
import ZilberPink.ArithmeticJets.Programs

/-!
# Normalizing arithmetic row matrices at a rational minor

Compute the determinant correction and the identity pivots.
Reindex the finite operators without changing their place bounds.
-/

namespace ZilberPink.Thermal.Rows

noncomputable section
variable {q l : ℕ} {J K : Type} [Fintype J] [DecidableEq J] [Field K]
  (A : Matrix (Fin q) (Fin l) ℚ) (p : Fin q ↪ Fin l) (V : Fin l → Matrix J J K)

def minor := A.submatrix id p

def coeff := (minor A p)⁻¹ * A

/-- The block in row i and column j after pivot normalization. -/
def normalized : Matrix (Fin q × J) (Fin l × J) K :=
  fun i j => (coeff A p i.1 j.1 : K) * ((V (p i.1))⁻¹ * V j.1) i.2 j.2

theorem normalized_apply (i : Fin q × J) (j : Fin l × J) :
    normalized A p V i j = (coeff A p i.1 j.1 : K) * ((V (p i.1))⁻¹ * V j.1) i.2 j.2 := rfl

theorem coeff_pivot (hp : (minor A p).det ≠ 0) (i j : Fin q) :
    coeff A p i (p j) = (1 : Matrix (Fin q) (Fin q) ℚ) i j := by
  change ((minor A p)⁻¹ * minor A p) i j = _
  rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hp)]

theorem normalized_pivot (hp : (minor A p).det ≠ 0) (hV : ∀ j, (V j).det = 1)
    (i j : Fin q × J) :
    normalized A p V i (p j.1,j.2) = (1 : Matrix (Fin q × J) (Fin q × J) K) i j := by
  rcases i with ⟨a,u⟩
  rcases j with ⟨b,v⟩
  rw [normalized_apply,coeff_pivot A p hp]
  by_cases he : a = b
  · subst b
    rw [Matrix.nonsing_inv_mul _ (by rw [hV]; exact isUnit_one)]
    simp [Matrix.one_apply]
  simp [he]

/-- The same pivot labels work at every complex embedding. -/
def pivots {d : ℕ} (V : Fin l → Matrix (Fin d) (Fin d) K) (hp : (minor A p).det ≠ 0)
    (hV : ∀ j, (V j).det = 1) (hq : 0 < q) (hd : 0 < d) (σ : K →+* ℂ) :
    Matrices.Pivots ((normalized A p V).map σ) where
  row := hq
  dim := hd
  label := p
  entry i j := by
    rw [Matrix.map_apply,normalized_pivot A p V hp hV]
    simp [Matrix.one_apply,apply_ite]

end
end ZilberPink.Thermal.Rows

namespace ZilberPink.Thermal.Rows

open scoped Kronecker
noncomputable section
variable {q l : ℕ} {J K : Type} [Fintype J] [DecidableEq J] [Field K]
  (A : Matrix (Fin q) (Fin l) ℚ) (p : Fin q ↪ Fin l) (V : Fin l → Matrix J J K)

/-- A full-row-rank scalar system always admits a choice of pivots. -/
theorem exists_minor (hA : q ≤ A.rank) : ∃ p : Fin q ↪ Fin l, (minor A p).det ≠ 0 := by
  obtain ⟨f,hf⟩ := FlagRank.independent_rows A.transpose (k:=q) (by rwa [Matrix.rank_transpose])
  let p : Fin q ↪ Fin l := ⟨f,fun _ _ e => hf.injective (congrArg A.transpose.row e)⟩
  have hi : LinearIndependent ℚ (minor A p).transpose.row := hf
  have hu := Matrix.linearIndependent_rows_iff_isUnit.mp hi
  refine ⟨p,?_⟩
  rw [← Matrix.det_transpose]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu).ne_zero

/-- The scalar row system with an endpoint matrix on each
column, before scores and row reduction. -/
def original : Matrix (Fin q × J) (Fin l × J) K :=
  fun i j => (A i.1 j.1 : K) * V j.1 i.2 j.2

/-- First mix the rows by the inverse scalar minor, then apply
the inverse of the matching pivot matrix in each row. -/
def pivotInverses : Matrix (Fin q × J) (Fin q × J) K :=
  let e := Equiv.prodComm J (Fin q)
  (Matrix.reindex e e) (Matrix.blockDiagonal fun i => (V (p i))⁻¹)

def correction : Matrix (Fin q × J) (Fin q × J) K :=
  pivotInverses p V * (((minor A p)⁻¹.map fun a => (a:K)) ⊗ₖ (1 : Matrix J J K))

private theorem pivotInverses_apply (i j : Fin q × J) :
    pivotInverses p V i j = if i.1 = j.1 then (V (p i.1))⁻¹ i.2 j.2 else 0 := rfl

private theorem undo_pivots : pivotInverses p V * original (coeff A p) V = normalized A p V := by
  ext ⟨a,u⟩ ⟨b,v⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type, normalized_apply,Matrix.mul_apply,Finset.mul_sum]
  simp only [pivotInverses_apply,original,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem det_pivotInverses (hV : ∀ j, (V j).det = 1) : (pivotInverses p V).det = 1 := by
  rw [pivotInverses,Matrix.det_reindex_self,Matrix.det_blockDiagonal]
  simp [Matrix.det_nonsing_inv,hV]

variable [CharZero K]

private theorem mix_rows (B : Matrix (Fin q) (Fin q) ℚ) :
    ((B.map fun a => (a:K)) ⊗ₖ (1 : Matrix J J K)) * original A V = original (B*A) V := by
  ext ⟨a,u⟩ ⟨b,v⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type]
  simp only [Matrix.kronecker_apply,Matrix.map_apply,Matrix.one_apply,original,mul_ite,
    mul_one,mul_zero,ite_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,↓reduceIte,
    Matrix.mul_apply,Rat.cast_sum,Rat.cast_mul,Finset.sum_mul,mul_assoc]

theorem normalized_eq : normalized A p V = correction A p V * original A V := by
  rw [correction,Matrix.mul_assoc,mix_rows,← undo_pivots A p V]
  rfl

theorem det_correction (hV : ∀ j, (V j).det = 1) :
    (correction A p V).det = ((minor A p).det : K)⁻¹ ^ Fintype.card J := by
  rw [correction,Matrix.det_mul,det_pivotInverses p V hV,one_mul,
    Matrix.det_kronecker,Matrix.det_one,one_pow,mul_one,← Rat.cast_det,Matrix.det_nonsing_inv]
  simp

/-- The determinant correction has the same nonzero value at every
embedding whenever the scalar minor is nonsingular. -/
theorem det_correction_map (hV : ∀ j, (V j).det = 1) (σ : K →+* ℂ) :
    ((correction A p V).map σ).det = ((minor A p).det : ℂ)⁻¹ ^ Fintype.card J := by
  change (σ.mapMatrix _).det = _
  rw [← σ.map_det,det_correction A p V hV,map_pow,map_inv₀,map_ratCast]

/-- Column scores commute with the row correction at every embedding. -/
theorem normalized_scored {d : ℕ} (V : Fin l → Matrix (Fin d) (Fin d) K)
    (σ : K →+* ℂ) (s : Fin l → ℝ) (τ : ℝ) :
    Matrices.scored ((normalized A p V).map σ) s τ =
      (correction A p V).map σ * Matrices.scored ((original A V).map σ) s τ := by
  rw [normalized_eq,Matrix.map_mul]
  ext i j
  simp only [Matrices.scored,Matrix.mul_apply,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => mul_left_comm _ _ _

end
end ZilberPink.Thermal.Rows

namespace ZilberPink.CauchyGate
open NumberField FrameTaylor Function Precision.LineApprox Real
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {L : FieldOfConstants} [NumberField L] (S : Finset L) (Q : ℕ)

/-- Per-place logarithmic growth rates for the two truncation lengths.
The denominators of frame entries affect only the offsets. -/
def infiniteRate (w : InfinitePlace L) : ℝ := log (8 * scale S w)

def finiteRate (v : FinitePlace L) : ℝ := log (scale S v) + log (v (Q:L))⁻¹

omit [NumberField L] in
theorem infiniteRate_nonneg (w : InfinitePlace L) : 0 ≤ infiniteRate S w :=
  log_nonneg (one_le_mul_of_one_le_of_one_le (by norm_num) (scale_one_le S w))

open private nat_inv_one_le from ZilberPink.ArithmeticJets.Heights in
theorem finiteRate_nonneg (hQ : 0 < Q) (v : FinitePlace L) : 0 ≤ finiteRate S Q v :=
  add_nonneg (log_nonneg (scale_one_le S v)) (log_nonneg (nat_inv_one_le hQ v))

private theorem support_nat_log (hQ : 0 < Q) :
    HasFiniteSupport (fun v : FinitePlace L => log (v (Q:L))⁻¹) :=
  (finite_exceptions L Q hQ).subset (fun v hv he => hv (by simp [show v (Q:L) = 1 from he]))

theorem support_finiteRate (hQ : 0 < Q) : HasFiniteSupport (finiteRate S Q) :=
  (support_scale S).add (support_nat_log Q hQ)

open private nat_log_sum from ZilberPink.ArithmeticJets.Heights in
/-- Exact average of the rates, with the finite places normalized
as in the product formula. -/
theorem mean_rate (hQ : 0 < Q) :
    ((∑ w : InfinitePlace L, (w.mult : ℝ) * infiniteRate S w) +
      ∑ᶠ v : FinitePlace L, finiteRate S Q v) / Module.finrank ℚ L =
      log 8 + (∑ x ∈ S, absoluteHeight x) + log (Q:ℝ) := by
  have ha (w : InfinitePlace L) : infiniteRate S w = log 8 + log (scale S w) :=
    log_mul (by norm_num) (zero_lt_one.trans_le (scale_one_le S w)).ne'
  have hd : (0:ℝ) < Module.finrank ℚ L := Nat.cast_pos.mpr Module.finrank_pos
  simp_rw [ha, mul_add]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  unfold finiteRate
  rw [finsum_add_distrib (support_scale S) (support_nat_log Q hQ), nat_log_sum hQ,
    div_eq_iff hd.ne']
  linarith only [scale_height S]

end
end ZilberPink.CauchyGate

namespace ZilberPink.CauchyGate
open NumberField FrameTaylor Real
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {L : FieldOfConstants} [NumberField L] {S : Finset L} {Q : ℕ}
    {b : FinitePlace L → ℝ} {E C H : ℝ} {k K d l : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {V : Matrix J J L}

private theorem size_of_log {x y : ℝ} (h : |log x| ≤ y) : x ≤ exp y := by
  by_cases hx : 0 < x
  · exact (log_le_iff_le_exp hx).mp ((le_abs_self _).trans h)
  exact (le_of_not_gt hx).trans (exp_pos y).le

theorem PlaceBounds.exp_infinite (h : PlaceBounds S b E C H Q k d l V)
    (hE : 0 ≤ E) (hk : k ≤ K) (τ : L →+* ℂ) :
    let B := exp (log 8 + 3*K*E + 12 * K * ((d:ℝ)+l) * infiniteRate S (InfinitePlace.mk τ))
    ‖V.map τ‖ ≤ B ∧ ‖(V⁻¹).map τ‖ ≤ B := by
  let R := infiniteRate S (InfinitePlace.mk τ)
  have hR := infiniteRate_nonneg S (InfinitePlace.mk τ)
  have ha : (4*(d:ℝ)+2*l)*R ≤ 4*((d:ℝ)+l)*R :=
    mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℝ) l]) hR
  have he : log 8 + 3*(k:ℝ)*(E+(4*(d:ℝ)+2*l)*R) ≤
      log 8 + 3*K*E + 12*K*((d:ℝ)+l)*R := by
    have hr : 0 ≤ R := hR
    calc
      _ ≤ log 8 + 3*(K:ℝ)*(E+4*((d:ℝ)+l)*R) := by gcongr
      _ = _ := by ring
  exact ⟨size_of_log ((h.1 τ).1.trans he),size_of_log ((h.1 τ).2.trans he)⟩

open private nat_inv_one_le from ZilberPink.ArithmeticJets.Heights in
theorem PlaceBounds.exp_finite (h : PlaceBounds S b E C H Q k d l V)
    (hQ : 0 < Q) (hk : k ≤ K) (v : FinitePlace L) (hb : 1 ≤ b v) (i j : J) :
    let B := exp (6*K*log (b v) + 12*K*((d:ℝ)+l)*finiteRate S Q v)
    v (V i j) ≤ B ∧ v (V⁻¹ i j) ≤ B := by
  have hq := nat_inv_one_le hQ v
  have hS := scale_one_le S v
  have hf : b v ^ (6*k) * (scale S v * (v (Q:L))⁻¹)^(6*(d+l)*k) ≤
      exp (6*K*log (b v) + 12*K*((d:ℝ)+l)*finiteRate S Q v) := by
    rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),log_pow,
      log_pow,log_mul (by positivity) (by positivity)]
    change _ + (↑(6*(d+l)*k):ℝ)*finiteRate S Q v ≤ _
    have hr := finiteRate_nonneg S Q hQ v
    have hB := log_nonneg hb
    push_cast
    rw [mul_right_comm (6:ℝ) ((d:ℝ)+l)]
    gcongr
    norm_num
  exact ⟨(h.2.1 i j v).1.trans hf,(h.2.1 i j v).2.trans hf⟩

end
end ZilberPink.CauchyGate

namespace ZilberPink.Thermal.Rows
open CauchyGate NumberField FrameTaylor GramLeak Real
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {q l : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {L : FieldOfConstants} [NumberField L]
    (A : Matrix (Fin q) (Fin l) ℚ) (p : Fin q ↪ Fin l) (V : Fin l → Matrix J J L)

/-- Normalized scalar coefficients contribute a fixed offset. -/
def scalars (L : FieldOfConstants) : Finset L :=
  Finset.univ.image (fun i : Fin q × Fin l => (coeff A p i.1 i.2 : L))

omit [NumberField L] in
private theorem scalar_le (i : Fin q) (j : Fin l) (v : L → ℝ) :
    v (coeff A p i j : L) ≤ scale (scalars A p L) v := by
  apply le_scale
  unfold scalars
  rw [Finset.mem_image]
  exact ⟨(i,j), Finset.mem_univ _, rfl⟩

omit [NumberField L] in
private theorem arch_le (τ : L →+* ℂ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ j, ‖(V j).map τ‖ ≤ B ∧ ‖((V j)⁻¹).map τ‖ ≤ B) :
    ‖(normalized A p V).map τ‖ ≤ (2:ℝ)^(q+l) * (scale (scalars A p L) (InfinitePlace.mk τ) * B^2) := by
  have hs := scale_one_le (scalars A p L) (InfinitePlace.mk τ)
  refine norm_blocks (by positivity) (fun i j => ?_)
  have he : block ((normalized A p V).map τ) i j =
      τ (coeff A p i j : L) • (((V (p i))⁻¹).map τ * (V j).map τ) := by
    rw [← Matrix.map_mul]
    ext x y
    exact map_mul τ _ _
  rw [he,norm_smul,pow_two]
  exact mul_le_mul (scalar_le A p i j (InfinitePlace.mk τ))
    ((Matrix.l2_opNorm_mul _ _).trans (mul_le_mul (h _).2 (h _).1 (norm_nonneg _) hB))
    (norm_nonneg _) (by positivity)

private theorem finite_le (v : FinitePlace L) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ a i j, v (V a i j) ≤ B ∧ v ((V a)⁻¹ i j) ≤ B) (i : Fin q × J) (j : Fin l × J) :
    v (normalized A p V i j) ≤ scale (scalars A p L) v * B^2 := by
  haveI : Nonempty J := ⟨i.2⟩
  have hs := scale_one_le (scalars A p L) v
  rw [normalized_apply,map_mul]
  refine mul_le_mul (scalar_le A p _ _ v) ?_ (v.val.nonneg _) (by positivity)
  rw [Matrix.mul_apply,pow_two]
  let f := fun a => (V (p i.1))⁻¹ i.2 a * V j.1 a j.2
  obtain ⟨a,_,ha⟩ := (show IsNonarchimedean v.val from v.add_le).finset_image_add_of_nonempty
    f Finset.univ_nonempty
  refine ha.trans ?_
  change v ((V (p i.1))⁻¹ i.2 a * V j.1 a j.2) ≤ _
  rw [map_mul]
  exact mul_le_mul (h _ _ _).2 (h _ _ _).1 (v.val.nonneg _) hB

end
end ZilberPink.Thermal.Rows

namespace ZilberPink.Thermal.Rows
open CauchyGate NumberField FrameTaylor GramLeak Real Function
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {q l : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {L : FieldOfConstants} [NumberField L]
    (A : Matrix (Fin q) (Fin l) ℚ) (p : Fin q ↪ Fin l) (V : Fin l → Matrix J J L)
    {S : Finset L} {b : FinitePlace L → ℝ} {E C H : ℝ} {Q K d e : ℕ}
    {k : Fin l → ℕ}

def archOffset (K : ℕ) (E : ℝ) (w : InfinitePlace L) : ℝ :=
  (q+l)*log 2 + log (scale (scalars A p L) w) + 2*log 8 + 6*K*E

def finOffset (K : ℕ) (b : FinitePlace L → ℝ) (v : FinitePlace L) : ℝ :=
  log (scale (scalars A p L) v) + 12*K*log (b v)

omit [NumberField L] in
theorem archOffset_nonneg (hE : 0 ≤ E) (w : InfinitePlace L) : 0 ≤ archOffset A p K E w := by
  have hs := log_nonneg (scale_one_le (scalars A p L) w)
  unfold archOffset
  positivity

theorem finOffset_nonneg (v : FinitePlace L) (hb : 1 ≤ b v) : 0 ≤ finOffset A p K b v := by
  have hs := log_nonneg (scale_one_le (scalars A p L) v)
  have hv := log_nonneg hb
  unfold finOffset
  positivity

open private ZilberPink.CauchyGate.support_log from ZilberPink.ArithmeticJets.Heights in
theorem support_finOffset (hb : HasFiniteMulSupport b) :
    HasFiniteSupport (finOffset A p K b) :=
  (support_scale (scalars A p L)).add (HasFiniteSupport.mul_right _ (ZilberPink.CauchyGate.support_log hb))

variable (h : ∀ j, PlaceBounds S b E C H Q (k j) d e (V j)) (hk : ∀ j, k j ≤ K)
include h hk

/-- Simultaneous Euclidean norm bound for the normalized row matrix.
The common slope is independent of the scalar minor and the register. -/
theorem arch_bound (hE : 0 ≤ E) (τ : L →+* ℂ) :
    let w := InfinitePlace.mk τ
    ‖(normalized A p V).map τ‖ ≤
      exp (archOffset A p K E w + 24*K*((d:ℝ)+e)*infiniteRate S w) := by
  let w := InfinitePlace.mk τ
  let X := scale (scalars A p L) w
  let Z := log 8 + 3*K*E + 12*K*((d:ℝ)+e)*infiniteRate S w
  have hX : 0 < X := zero_lt_one.trans_le (scale_one_le _ _)
  have h₁ := arch_le A p V τ (exp_pos Z).le (fun j => (h j).exp_infinite hE (hk j) τ)
  refine h₁.trans_eq ?_
  change (2:ℝ)^(q+l) * (X * (exp Z)^2) = _
  rw [← exp_log (by positivity : 0 < (2:ℝ)^(q+l)),← exp_log hX,← exp_nat_mul,
    ← exp_add,← exp_add, log_pow]
  congr 1
  unfold archOffset Z X
  push_cast
  ring

theorem finite_bound (hQ : 0 < Q) (v : FinitePlace L) (hb : 1 ≤ b v)
    (i : Fin q × J) (j : Fin l × J) :
    v (normalized A p V i j) ≤
      exp (finOffset A p K b v + 24*K*((d:ℝ)+e)*finiteRate S Q v) := by
  let X := scale (scalars A p L) v
  let Z := 6*K*log (b v) + 12*K*((d:ℝ)+e)*finiteRate S Q v
  have hX : 0 < X := zero_lt_one.trans_le (scale_one_le _ _)
  refine (finite_le A p V v (exp_pos Z).le
    (fun a => (h a).exp_finite hQ (hk a) v hb) i j).trans_eq ?_
  change X * (exp Z)^2 = _
  rw [← exp_log hX,← exp_nat_mul,← exp_add]
  congr 1
  unfold finOffset Z X
  ring

/-- Squared norm version used in the operator condition of the
arithmetic prices. No factor grows with the number of replicas. -/
theorem operator_bound (hE : 0 ≤ E) (τ : L →+* ℂ) (v : Fin l × J → ℂ) :
    let w := InfinitePlace.mk τ
    let B := archOffset A p K E w + 24*K*((d:ℝ)+e)*infiniteRate S w
    ∑ i, ‖((normalized A p V).map τ).mulVec v i‖^2 ≤ (exp B)^2 * ∑ j, ‖v j‖^2 := by
  let M := (normalized A p V).map τ
  have h₁ := arch_bound A p V h hk hE τ
  have h₂ := (M.l2_opNorm_mulVec (WithLp.toLp 2 v)).trans
    (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
  have hh := pow_le_pow_left₀ (norm_nonneg _) h₂ 2
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hh
  exact hh

end
end ZilberPink.Thermal.Rows

namespace ZilberPink.CauchyGate

open CauchyJet Matrix FrameTaylor NumberField
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {I J : Type}

private theorem undo {R : Type} (A : Matrix I I R) (e f : J ≃ I) :
    (A.submatrix e f).submatrix e.symm f.symm = A := by ext; simp

variable [Fintype I] [Fintype J]

private theorem norm_comp (e : I ≃ J) (v : J → ℂ) : ‖eu (v ∘ e)‖ = ‖eu v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.norm_sq_eq]
  exact e.sum_comp (fun x => ‖v x‖^2)

variable [DecidableEq I] [DecidableEq J]

private theorem norm_le (V : Matrix I I ℂ) (e f : J ≃ I) : ‖V.submatrix e f‖ ≤ ‖V‖ := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  change ‖eu ((V.submatrix e f).mulVec v.ofLp)‖ ≤ ‖V‖ * ‖v‖
  rw [submatrix_mulVec_equiv,norm_comp]
  have h := V.l2_opNorm_mulVec (eu (v.ofLp ∘ f.symm))
  rw [norm_comp] at h
  exact h

private theorem norm_eq (V : Matrix I I ℂ) (e f : J ≃ I) : ‖V.submatrix e f‖ = ‖V‖ := by
  refine le_antisymm (norm_le V e f) ?_
  simpa only [undo] using norm_le (V.submatrix e f) e.symm f.symm

theorem norm_reindex (e : I ≃ J) (V : Matrix I I ℂ) : ‖reindex e e V‖ = ‖V‖ :=
  norm_eq V e.symm e.symm

theorem Approx.relabel {t C : ℝ} {B A : Matrix I I ℂ} (h : Approx t C B A)
    (e f : J ≃ I) : Approx t C (B.submatrix e f) (A.submatrix e f) :=
  ⟨h.nonneg,h.le_one,h.one_le,(norm_eq B e f).le.trans h.norm_le,(norm_eq (A-B) e f).le.trans h.error⟩

variable {L : FieldOfConstants}

private theorem norm_map (V : Matrix I I L) (e f : J ≃ I) (τ : L →+* ℂ) :
    ‖(V.submatrix e f).map τ‖ = ‖V.map τ‖ :=
  norm_eq (V.map τ) e f

variable [NumberField L]

private theorem fin_le (A : Matrix I I L) (e f : J ≃ I) (w : FinitePlace L) :
    finiteSize (A.submatrix e f) w ≤ finiteSize A w := by
  let h (i : Option (I × I)) := i.elim 1 (fun p => max (w (A p.1 p.2)) (w (A⁻¹ p.1 p.2)))
  have hh (i j) : max (w (A i j)) (w (A⁻¹ i j)) ≤ finiteSize A w :=
    le_ciSup (Set.finite_range h).bddAbove (some (i,j))
  unfold finiteSize
  rw [Matrix.inv_submatrix_equiv]
  apply ciSup_le
  rintro (_|⟨i,j⟩)
  · exact finiteSize_one_le A w
  exact max_le ((le_max_left ..).trans (hh (e i) (f j))) ((le_max_right ..).trans (hh (f i) (e j)))

private theorem fin_eq (A : Matrix I I L) (e f : J ≃ I) (w : FinitePlace L) :
    finiteSize (A.submatrix e f) w = finiteSize A w := by
  apply le_antisymm (fin_le A e f w)
  simpa only [undo] using fin_le (A.submatrix e f) e.symm f.symm w

theorem operatorHeight_submatrix (V : Matrix I I L) (e f : J ≃ I) :
    operatorHeight (V.submatrix e f) = operatorHeight V := by
  simp only [operatorHeight,inv_submatrix_equiv,norm_map,fin_eq]

variable {V : Matrix I I L} {S : Finset L} {b : FinitePlace L → ℝ} {E C H : ℝ} {Q k d l : ℕ}

/-- The row and column orderings can be chosen independently.
For the inverse the two orderings are exchanged. -/
theorem PlaceBounds.relabel (h : PlaceBounds S b E C H Q k d l V) (e f : J ≃ I) :
    PlaceBounds S b E C H Q k d l (V.submatrix e f) := by
  unfold PlaceBounds
  rw [operatorHeight_submatrix,inv_submatrix_equiv]
  simp only [norm_map]
  exact ⟨h.1,fun i j w => ⟨(h.2.1 (e i) (f j) w).1,(h.2.1 (f i) (e j) w).2⟩,h.2.2⟩

theorem PlaceBounds.reindex (e : I ≃ J) (h : PlaceBounds S b E C H Q k d l V) :
    PlaceBounds S b E C H Q k d l (Matrix.reindex e e V) := h.relabel e.symm e.symm

end
end ZilberPink.CauchyGate

namespace ZilberPink.CauchyGate

open Matrix RiemannCover ArithmeticFrame FrameTaylor Thermal
open scoped Matrix.Norms.L2Operator
noncomputable section

theorem Approx.reindex {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    {B A : Matrix I I ℂ} {t C : ℝ} (h : Approx t C B A) (e : I ≃ J) :
    Approx t C (Matrix.reindex e e B) (Matrix.reindex e e A) := h.relabel e.symm e.symm

namespace Program
variable {P : Finset ℂ} {n : ℕ} {M : Model P n} [PathConnectedSpace M.Ω]
    {G F : Type} [Group G] {D : Deck M G} {h : M.IsArithmetic}
    {A : Frame D h} {x : M.Ω} {v : F → List M.Ω} {δ : ℝ} {m b₀ Q : ℕ}
    {K : FieldOfConstants} [NumberField K] {p t : Finset K}

/-- Number the doubled modes of every column in the same way.
The field and bounds are chosen before the register, mode count
and programs. Every nonsingular scalar minor then gives thermal
identity pivots, simultaneously at all complex embeddings. -/
theorem Estimates.rows (H : Estimates A x v δ m b₀ p t Q) :
    ∃ (L : FieldOfConstants) (_ : NumberField L) (hKL : K ≤ L)
      (b : NumberField.FinitePlace L → ℝ) (E C U : ℝ),
      (∀ w, 1 ≤ b w) ∧ Function.HasFiniteMulSupport b ∧ 0 ≤ E ∧ 0 ≤ C ∧ 1 ≤ U ∧
      let f := (IntermediateField.inclusion hKL).toRingHom
      let S := factors (p.image f) (t.image f)
      ∀ (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (ρ : G →* Equiv.Perm I)
        (l : ℕ) (s : Fin l → List (Instruction F I)) (d : ℕ), 0 < d →
        let J := Modes I d ⊕ Modes I d
        let e := Fintype.equivFin J
        ∃ V : Fin l → Matrix (Fin (Fintype.card J)) (Fin (Fintype.card J)) L,
          (∀ j, let k := (s j).length * (b₀ + 1)
            let T := matrix A x v ρ (s j) m d
            (V j).map (algebraMap L ℂ) = reindex e e T ∧
            ((V j)⁻¹).map (algebraMap L ℂ) = reindex e e T⁻¹ ∧ (V j).det = 1 ∧
            PlaceBounds S b E C (coordinateCost p t) Q k d (m*d) (V j) ∧
            ∀ R : Reading M x v δ m,
              let τ := R.σ.toRingHom.comp (algebraMap L ℂ)
              let u := eval (fun a => ρ (R.label D a)) (s j)
              Approx ((1/2:ℝ)^d) (1+cost (U^k)) (reindex e e (ideal d u)) ((V j).map τ) ∧
                Approx ((1/2:ℝ)^d) (1+cost (U^k)) (reindex e e (ideal d u⁻¹)) (((V j)⁻¹).map τ)) ∧
          ∀ {q : ℕ}, 0 < q → ∀ (B : Matrix (Fin q) (Fin l) ℚ) (a : Fin q ↪ Fin l),
            (Rows.minor B a).det ≠ 0 → ∀ τ : L →+* ℂ,
            ∃ P : Matrices.Pivots ((Rows.normalized B a V).map τ), P.label = a := by
  obtain ⟨L,hL,hKL,b,E,C,U,hb,hf,hE,hC,hU,hV⟩ := H
  haveI := hL
  refine ⟨L,hL,hKL,b,E,C,U,hb,hf,hE,hC,hU,?_⟩
  dsimp only
  intro I _ _ _ ρ l s d hd
  let J := Modes I d ⊕ Modes I d
  let e := Fintype.equivFin J
  choose W h₁ h₂ hdet hp ha using fun j => hV I ρ (s j) d
  let V (j) := reindex e e (W j)
  have he (j) : (V j).det = 1 := (det_reindex_self e (W j)).trans (hdet j)
  refine ⟨V,?_,?_⟩
  · intro j
    refine ⟨congrArg (reindex e e) (h₁ j),?_,he j,(hp j).reindex e,fun R => ?_⟩
    · rw [show (V j)⁻¹ = _ from inv_reindex e e (W j)]
      exact congrArg (reindex e e) (h₂ j)
    rw [show (V j)⁻¹ = _ from inv_reindex e e (W j)]
    exact ⟨(ha j R).1.reindex e,(ha j R).2.reindex e⟩
  · intro q hq B a hB τ
    haveI : Nonempty J := ⟨.inl (⟨0,hd⟩,Classical.arbitrary I)⟩
    exact ⟨Rows.pivots B a V hB he hq Fintype.card_pos τ,rfl⟩

end Program
end
end ZilberPink.CauchyGate
