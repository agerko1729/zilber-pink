import Mathlib.Analysis.Convex.Slope
import ZilberPink.Spectrum.Presentations.Operations
import ZilberPink.Spectrum.Presentations.Valuation

/-!
# Literal comparison on solution rows

An output-preserving map on solutions differs from the prescribed
output map on all columns by a combination of the equation rows.
See §B2 of OpenAI, *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum
open Matrix
noncomputable section

namespace Presentation
variable {I J V X Y : Type} [Fintype I] [Fintype V] [Fintype X] [Fintype Y]

private theorem factor_rows (A : Matrix I X ℂ) (B : Matrix J X ℂ) (ha : Full A)
    (h : ∀ x, A.mulVec x = 0 → B.mulVec x = 0) : ∃ H : Matrix J I ℂ, B = H*A := by
  classical
  obtain ⟨L,hl⟩ := mulVec_surjective_iff_exists_right_inverse.mp ((full_iff_surjective A).mp ha)
  refine ⟨B*L,mulVec_injective (funext fun x => ?_)⟩
  have hy : A.mulVec (x - L.mulVec (A.mulVec x)) = 0 := by
    rw [mulVec_sub,mulVec_mulVec,hl,one_mulVec,sub_self]
  have he := h _ hy
  rwa [mulVec_sub,sub_eq_zero,mulVec_mulVec,mulVec_mulVec] at he

theorem literal_rows (R : Matrix (I ⊕ V) X ℂ) (S : Matrix (J ⊕ V) Y ℂ) (W : Matrix Y X ℂ)
    (hR : Full R) (h : ∀ x, (equations R).mulVec x = 0 →
      (equations S).mulVec (W.mulVec x) = 0 ∧
      (S.submatrix Sum.inr id).mulVec (W.mulVec x) = (R.submatrix Sum.inr id).mulVec x) :
    ∃ H : Matrix (J ⊕ V) I ℂ, S*W = H * equations R + fromRows 0 (R.submatrix Sum.inr id) := by
  let T : Matrix (J ⊕ V) X ℂ := fromRows 0 (R.submatrix Sum.inr id)
  have hz (x) (hx : (equations R).mulVec x = 0) : (S*W - T).mulVec x = 0 := by
    obtain ⟨ha,hb⟩ := h x hx
    unfold T
    rw [sub_mulVec,sub_eq_zero,← mulVec_mulVec,fromRows_mulVec,zero_mulVec]
    funext i
    cases i with
    | inl j => exact congrFun ha j
    | inr v => exact congrFun hb v
  obtain ⟨H,he⟩ := factor_rows (equations R) (S*W - T) hR.equations hz
  exact ⟨H,sub_eq_iff_eq_add.mp he⟩

end Presentation

namespace Raw
variable {κ I J : Type} [Fintype κ] [DecidableEq κ] [Fintype I] {n : ℕ}

theorem cloudSum_mul (D E : κ → Type) [∀ i, Fintype (D i)] [∀ i, Fintype (E i)]
    (A : Matrix I (∀ i, D i) ℂ) (M : Fin n → ∀ j, Matrix (E j) (D j) ℂ) (G : Matrix J I ℂ) :
    cloudSum D E (G*A) M = G * cloudSum D E A M := by
  ext r y
  simp only [cloudSum,mul_apply,Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => mul_left_comm _ _ _

end Raw
end
end ZilberPink.Spectrum

/-!
## Adding one tagged cloud to the other

A sum of product maps from the right to the left alphabet
gives a shear on the tagged columns. The identity costs
one extra summand.
-/

namespace ZilberPink.Spectrum.Raw
open Matrix Adelic.Operator
noncomputable section
variable {κ I : Type} {n : ℕ} (D E : κ → Type)

open Classical in
def shearMap (M : Fin n → ∀ j, Matrix (D j) (E j) ℂ) :
    Fin (n+1) → ∀ j, Matrix (D j ⊕ E j) (D j ⊕ E j) ℂ :=
  Fin.cases (fun _ => 1) (fun k j => fromBlocks 0 (M k j) 0 0)

variable [∀ j, Fintype (D j)] [∀ j, Fintype (E j)]

theorem shearMap_bound (M : Fin n → ∀ j, Matrix (D j) (E j) ℂ)
    (b : κ → ℝ) (hb : ∀ j, 1 ≤ b j) (hM : ∀ k j, ComplexBound (M k j) (b j))
    (k : Fin (n+1)) (j : κ) : ComplexBound (shearMap D E M k j) (b j) := by
  classical
  intro u
  induction k using Fin.cases with
  | zero =>
    have he (i) : act (shearMap D E M 0 j) u i = u i := by
      change (∑ x, (1 : Matrix (D j ⊕ E j) _ ℂ) i x * u x) = _
      simp [one_apply,ite_mul]
    simp only [he]
    exact le_mul_of_one_le_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) (one_le_pow₀ (hb j))
  | succ k =>
    have hl (i) : act (shearMap D E M k.succ j) u (.inl i) = act (M k j) (u ∘ Sum.inr) i := by
      simp [act,shearMap,Fintype.sum_sum_type]
    have hr (i) : act (shearMap D E M k.succ j) u (.inr i) = 0 := by
      simp [act,shearMap,Fintype.sum_sum_type]
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [hl,hr,norm_zero,zero_pow two_ne_zero,Finset.sum_const_zero,add_zero]
    exact (hM k j (u ∘ Sum.inr)).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (sq_nonneg _))

variable [Fintype κ] [DecidableEq κ]
    (A : Matrix I (∀ i, D i) ℂ) (B : Matrix I (∀ i, E i) ℂ)

open private sum_image from ZilberPink.Spectrum.Restriction in
private theorem contract_tags (r : I) (u : (∀ j, D j ⊕ E j) → ℂ) :
    ∑ x, u x * tagRows D E A B r x =
      (∑ x, u (fun j => .inl (x j)) * A r x) + ∑ x, u (fun j => .inr (x j)) * B r x := by
  classical
  simp only [tagRows,mul_add,Finset.sum_add_distrib,sum_image]

theorem cloudSum_shear [Nonempty κ] (M : Fin n → ∀ j, Matrix (D j) (E j) ℂ) :
    cloudSum _ _ (tagRows D E A B) (shearMap D E M) = tagRows D E (A + cloudSum E D B M) B := by
  classical
  let C := fun j => D j ⊕ E j
  ext r y
  change (∑ k, ∑ x, (∏ j, shearMap D E M k j (y j) (x j)) * tagRows D E A B r x) = _
  have hid : (∑ x, (∏ j, shearMap D E M 0 j (y j) (x j)) * tagRows D E A B r x) =
      tagRows D E A B r y := by
    simp [shearMap,one_apply,Fintype.prod_boole,← funext_iff,ite_mul]
  rw [Fin.sum_univ_succ,hid]
  by_cases hl : ∃ x : ∀ j, D j, (fun j => Sum.inl (x j)) = y
  · obtain ⟨y',rfl⟩ := hl
    simp only [tagRows_inl, Matrix.add_apply,cloudSum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [contract_tags]
    simp [shearMap]
  have hh : ∃ j, ∃ t, y j = Sum.inr t := by
    by_contra! hn
    have hs (j) : ∃ x, Sum.inl x = y j := by
      cases he : y j with
      | inl x => exact ⟨x,rfl⟩
      | inr t => exact (hn j t he).elim
    choose x hx using hs
    exact hl ⟨x,funext hx⟩
  obtain ⟨j,t,hj⟩ := hh
  have h0 (k : Fin n) (x : ∀ j, C j) : (∏ i, shearMap D E M k.succ i (y i) (x i)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    rw [hj]
    cases x j <;> rfl
  simp [h0,tagRows,not_exists.mp hl]

end
end ZilberPink.Spectrum.Raw

/-!
## Lifting a map of presentations to their tagged join

If the right rows recover the left outputs modulo the
left equations, a cloud shear recovers the join modulo
a triangular row operation.
-/

namespace ZilberPink.Spectrum.Presentation
open Matrix Raw
noncomputable section
variable {κ I J V : Type} [Fintype κ] [DecidableEq κ]
    (D E : κ → Type) [∀ i, Fintype (D i)] [∀ i, Fintype (E i)]
    (A : Matrix (I ⊕ V) (∀ i, D i) ℂ) (B : Matrix (J ⊕ V) (∀ i, E i) ℂ)

local notation "T" => Matrix.submatrix (joinRows 1 (pair D E A B)) (Equiv.symm (Equiv.sumAssoc I J V)) id

private theorem reassoc_join :
    T = tagRows D E (fromRows (equations A) (fromRows 0 (A.submatrix Sum.inr id)))
      (fromRows 0 B) := by
  rw [joinRows_eq]
  ext (i|j|v) x
  · rfl
  · rfl
  simp only [leftPart,one_smul]
  rfl

variable [Nonempty κ] [Fintype I] [Fintype J] [Fintype V]
    [DecidableEq I] [DecidableEq J] [DecidableEq V] (H : Matrix (J ⊕ V) I ℂ)
    {n : ℕ} (M : Fin n → ∀ j, Matrix (D j) (E j) ℂ)
    (h : cloudSum E D B M = H * equations A + fromRows 0 (A.submatrix Sum.inr id))
include h

theorem join_shear :
    fromBlocks 1 0 H 1 * T = cloudSum _ _ (pair D E (equations A) B) (shearMap D E M) := by
  rw [reassoc_join,pair,cloudSum_shear,mul_tagRows,fromBlocks_mul_fromRows,fromBlocks_mul_fromRows]
  simp only [Matrix.one_mul,Matrix.zero_mul,Matrix.mul_zero,zero_add,add_zero,← h]
  congr 1
  ext (i|j) x <;> simp [cloudSum]

end
end ZilberPink.Spectrum.Presentation

/-!
## From a map on solutions to a quantitative bound on the gap

A map between variable spaces takes solutions to solutions and
preserves the output. Suppose the induced map of generators is
realized on the cloud by a finite sum of products. Its cost
bounds the extra volume in the join. We only need a bound for
the forward shear, since the old and new joins have identical
equation rows.
-/

namespace ZilberPink.Spectrum.Adelic.Evaluation
open NumberField Presentation
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b)
    {κ I J V : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [Fintype I] [Fintype J] [Fintype V]
    (h : κ → ℝ) (v : InfinitePlace K) (d : ℝ)
    (D E : κ → Type) [∀ j, Fintype (D j)] [∀ j, Fintype (E j)]

local notation "L" => fun j => D j ⊕ E j
local notation "𝒱" => U.rowTotal ht hw h v d

variable (A : Matrix (I ⊕ V) (∀ j, D j) ℂ) (B : Matrix (J ⊕ V) (∀ j, E j) ℂ)
    (ha : Full A) (hb : Full B)
local notation "T" => pair D E A B
local notation "q" => U.presented ht hw h v d

open Matrix Operator Raw

def directedGap := q L (joinRows 1 T) - q E B

variable {n : ℕ} (M : Fin n → ∀ j, Matrix (D j) (E j) ℂ)
    (b : κ → ℝ) (h1 : ∀ j, 1 ≤ b j) (hm : ∀ k j, ComplexBound (M k j) (b j))

include hd ha hb h1 hm in
theorem gap_shear (H : Matrix (J ⊕ V) I ℂ)
    (he : cloudSum E D B M = H * equations A + fromRows 0 (A.submatrix Sum.inr id)) :
    0 ≤ U.directedGap ht hw h v d D E A B ∧ U.directedGap ht hw h v d D E A B ≤
      Fintype.card (I ⊕ (J ⊕ V)) * cloudCost τ h (n+1) b := by
  classical
  refine ⟨sub_nonneg.mpr (U.presented_le_join ht hw hd h v d D E A B ha hb),?_⟩
  let G := fromBlocks (1 : Matrix I I ℂ) 0 H (1 : Matrix (J ⊕ V) (J ⊕ V) ℂ)
  let R := (joinRows 1 T).submatrix (Equiv.sumAssoc I J V).symm id
  have hg : G.det = 1 := by rw [show G = fromBlocks 1 0 H 1 from rfl,det_fromBlocks_zero₁₂]; simp
  have hr : Full R := (((Full.pair D E ha hb).mix 1).equations).submatrix (Equiv.sumAssoc I J V).symm.injective
  have hs : G*R = cloudSum L L (pair D E (equations A) B) (shearMap D E M) :=
    join_shear D E A B H M he
  have hf : Full (G*R) := hr.basis 1 H 1 (by simp) (by simp)
  have hl := U.rowTotal_cloudSum ht hw hd h v d L L (pair D E (equations A) B) (Nat.succ_pos n)
    (shearMap D E M) b (fun j => zero_lt_one.trans_le (h1 j)) (shearMap_bound D E M b h1 hm)
    (Full.pair D E ha.equations hb) (hs ▸ hf)
  rw [← hs,U.rowTotal_mul ht hw hd _ _ _ _ _ _ (hg.trans_ne one_ne_zero) hr,hg,norm_one,
    Real.log_one,mul_zero,add_zero] at hl
  unfold R at hl
  rw [U.rowTotal_submatrix,U.rowTotal_pair ht hw hd _ _ _ D E _ _ ha.equations hb] at hl
  unfold directedGap presented
  rw [equations_join,U.rowTotal_pair ht hw hd _ _ _ D E _ _ ha.equations hb.equations]
  linarith only [hl]

include hd h1 hm in
theorem gap_map {X Y : Type} [Fintype X] [Fintype Y]
    (P : Matrix X (∀ j, D j) ℂ) (Q : Matrix Y (∀ j, E j) ℂ) (hp : Full P) (hq : Full Q)
    (R : Matrix (I ⊕ V) X ℂ) (S : Matrix (J ⊕ V) Y ℂ) (hr : Full R) (hs : Full S)
    (G : Matrix Y X ℂ) (he : cloudSum E D Q M = G*P)
    (hi : ∀ x, (equations R).mulVec x = 0 →
      (equations S).mulVec (G.mulVec x) = 0 ∧
      (S.submatrix Sum.inr id).mulVec (G.mulVec x) = (R.submatrix Sum.inr id).mulVec x) :
    0 ≤ U.directedGap ht hw h v d D E (R*P) (S*Q) ∧
      U.directedGap ht hw h v d D E (R*P) (S*Q) ≤
        Fintype.card (I ⊕ (J ⊕ V)) * cloudCost τ h (n+1) b := by
  obtain ⟨H,hH⟩ := literal_rows R S G hr hi
  apply U.gap_shear ht hw hd h v d D E _ _ (hr.mul hp) (hs.mul hq) M b h1 hm H
  rw [cloudSum_mul,he,← Matrix.mul_assoc,hH,Matrix.add_mul,Matrix.mul_assoc]
  congr 1
  ext (j|w) x
  · simp [Matrix.mul_apply]
  rfl

end
end ZilberPink.Spectrum.Adelic.Evaluation

/-!
## Presentation volumes without a reference correction

The joint rows and the equation rows each incur a bounded correction.
A directed gap uses two such differences.
-/

namespace ZilberPink.Spectrum.Adelic.Evaluation
open NumberField Presentation
noncomputable section

private theorem sub_error {s x y z w b : ℝ} (hs : 0 < s)
    (hx : |x-y|/s ≤ b) (hz : |z-w|/s ≤ b) : |(x-z)-(y-w)|/s ≤ 2*b := by
  rw [div_le_iff₀ hs,abs_le] at hx hz ⊢
  constructor <;> linarith

variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b)
    {κ I J V : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [Fintype I] [Fintype J] [Fintype V]
    (h : κ → ℝ) (v : InfinitePlace K)
    (D E : κ → Type) [∀ j, Fintype (D j)] [∀ j, Fintype (E j)]
    (A : Matrix (I ⊕ V) (∀ j, D j) ℂ) (B : Matrix (J ⊕ V) (∀ j, E j) ℂ)

/-- Uncorrected total log volume for the equation and output rows of a presentation. -/
def ppVolume :=
  let X := Raw.rows D A
  let Y := Raw.rows D (equations A)
  rowSize X * U.hubVolume ht hw (Placement.plane h) v X -
    rowSize Y * U.hubVolume ht hw (Placement.plane h) v Y

def ppGap :=
  U.ppVolume ht hw h v (fun j => D j ⊕ E j) (joinRows 1 (pair D E A B)) - U.ppVolume ht hw h v E B

variable {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
include hd hs hC

theorem presented_error (hm : (Fintype.card (I ⊕ V):ℝ) ≤ C*s) :
    |U.ppVolume ht hw h v D A - U.presented ht hw h v s D A| / s ≤
      2 * (∑ j, |h j|) * (1+C^2) := by
  have hi : (Fintype.card I:ℝ) ≤ C*s :=
    (Nat.cast_le.mpr (by rw [Fintype.card_sum]; omega)).trans hm
  have ha := U.total_error ht hw hd h v (Raw.rows D A) hs hC hm
  have he := U.total_error ht hw hd h v (Raw.rows D (equations A)) hs hC hi
  rw [abs_sub_comm, mul_assoc]
  exact sub_error hs ha he

theorem gap_error (hm : (Fintype.card (I ⊕ (J ⊕ V)):ℝ) ≤ C*s) :
    |U.ppGap ht hw h v D E A B - U.directedGap ht hw h v s D E A B| / s ≤
      4 * (∑ j, |h j|) * (1+C^2) := by
  have hj : (Fintype.card (J ⊕ V):ℝ) ≤ C*s :=
    (Nat.cast_le.mpr (by simp only [Fintype.card_sum]; omega)).trans hm
  have ha : (Fintype.card ((I ⊕ J) ⊕ V):ℝ) ≤ C*s := by
    simpa only [Fintype.card_sum,add_assoc] using hm
  have hu := U.presented_error ht hw hd h v _ (joinRows 1 (pair D E A B)) hs hC ha
  have hb := U.presented_error ht hw hd h v E B hs hC hj
  exact (sub_error hs hu hb).trans_eq (by ring)

end
end ZilberPink.Spectrum.Adelic.Evaluation

/-!
## Valuation error for uncorrected total log volumes

After division by the reference dimension the valuation defect
vanishes with the total cloud height when
the row ratio remains bounded.
-/

namespace ZilberPink.Spectrum.Adelic.Evaluation
open NumberField Presentation
noncomputable section

variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b)
    {κ I J V : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [Fintype I] [Fintype J] [Fintype V]
    (h : κ → ℝ) (v : InfinitePlace K)
    (D E : κ → Type) [∀ j, Fintype (D j)] [∀ j, Fintype (E j)]
    (A : Matrix (I ⊕ V) (∀ j, D j) ℂ) (B : Matrix (J ⊕ V) (∀ j, E j) ℂ)
    (ha : Full A) (hb : Full B) {s C : ℝ} (hs : 0 < s) (hC : 0 ≤ C)
    (hm : (Fintype.card ((I ⊕ V) ⊕ (J ⊕ V)):ℝ) ≤ C*s)

local notation "L" => fun j => D j ⊕ E j
local notation "T" => pair D E A B
local notation "q" => U.ppVolume ht hw h v

include hd ha hb hs hC hm

theorem valuation_error :
    |(q L (joinRows 1 T) + q L (mix (-1) T)) - (q D A + q E B)| / s ≤
      8 * (∑ j, |h j|) * (1+C^2) := by
  have h₁ : (Fintype.card (I ⊕ V):ℝ) ≤ C*s :=
    (Nat.cast_le.mpr (by simp only [Fintype.card_sum]; omega)).trans hm
  have h₂ : (Fintype.card (J ⊕ V):ℝ) ≤ C*s :=
    (Nat.cast_le.mpr (by simp only [Fintype.card_sum]; omega)).trans hm
  have h₃ : (Fintype.card ((I ⊕ J) ⊕ V):ℝ) ≤ C*s :=
    (Nat.cast_le.mpr (by simp only [Fintype.card_sum]; omega)).trans hm
  have h₄ : (Fintype.card (((I ⊕ J) ⊕ V) ⊕ V):ℝ) ≤ C*s := by
    rw [Fintype.card_congr (shuffle (I:=I) (J:=J) (V:=V))]
    exact hm
  have e₁ := U.presented_error ht hw hd h v D A hs hC h₁
  have e₂ := U.presented_error ht hw hd h v E B hs hC h₂
  have e₃ := U.presented_error ht hw hd h v L (joinRows 1 T) hs hC h₃
  have e₄ := U.presented_error ht hw hd h v L (mix (-1) T) hs hC h₄
  have he := U.presented_valuation ht hw hd h v s D E A B ha hb
  rw [div_le_iff₀ hs,abs_le] at e₁ e₂ e₃ e₄ ⊢
  constructor <;> linarith only [he,e₁,e₂,e₃,e₄]

end
end ZilberPink.Spectrum.Adelic.Evaluation

namespace ZilberPink.Spectrum.Presentation

/-- The increment of the entropy correction increases with the initial row count. -/
theorem log_increment {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (x+a)*Real.log (x+a) + (x+b)*Real.log (x+b) ≤
      x*Real.log x + (x+a+b)*Real.log (x+a+b) := by
  rcases ha.eq_or_lt with rfl | ha
  · simp
  rcases hb.eq_or_lt with rfl | hb
  · simp [add_comm]
  have hz : x+a+b ∈ Set.Ici (0:ℝ) := add_nonneg (add_nonneg hx ha.le) hb.le
  have h₁ := Real.convexOn_mul_log.secant_mono_aux1 hx hz (show x < x+a by linarith) (by linarith)
  have h₂ := Real.convexOn_mul_log.secant_mono_aux1 hx hz (show x < x+b by linarith) (by linarith)
  exact le_of_mul_le_mul_left (by linarith only [h₁,h₂]) (add_pos ha hb)

end ZilberPink.Spectrum.Presentation

/-!
## Directed gaps before the outer limit

The correction to the directed gap is a mixed increment
of the convex function x log x. It is independent of the
reference dimension and nonnegative. Hence monotonicity
holds for the uncorrected gap even at a finite cloud size.
-/

namespace ZilberPink.Spectrum.Adelic.Evaluation
open NumberField Presentation
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b)
    {κ I J V : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [Fintype I] [Fintype J] [Fintype V]
    (h : κ → ℝ) (v : InfinitePlace K) (d : ℝ)
    (D E : κ → Type) [∀ j, Fintype (D j)] [∀ j, Fintype (E j)]

local notation "L" => fun j => D j ⊕ E j
local notation "𝒱" => U.rowTotal ht hw h v d

variable (A : Matrix (I ⊕ V) (∀ j, D j) ℂ) (B : Matrix (J ⊕ V) (∀ j, E j) ℂ)
    (ha : Full A) (hb : Full B)
local notation "T" => pair D E A B
local notation "q" => U.presented ht hw h v d

private def weight (x : ℝ) := x * Real.log x

local notation "i₀" => (Fintype.card I : ℝ)
local notation "j₀" => (Fintype.card J : ℝ)
local notation "v₀" => (Fintype.card V : ℝ)

private theorem ppVolume_correction :
    U.ppVolume ht hw h v D A = q D A + Placement.excess W h *
      (weight (i₀+v₀) - weight i₀ - v₀*Real.log d) := by
  unfold ppVolume presented rowTotal total
  dsimp only
  rw [show rowSize (Raw.rows D A) = (Fintype.card (I ⊕ V):ℝ) from rfl,
    show rowSize (Raw.rows D (equations A)) = i₀ from rfl, Fintype.card_sum,Nat.cast_add]
  unfold weight
  ring

private theorem ppGap_correction :
    U.ppGap ht hw h v D E A B = U.directedGap ht hw h v d D E A B + Placement.excess W h *
      (weight j₀ + weight (j₀+i₀+v₀) - weight (j₀+i₀) - weight (j₀+v₀)) := by
  unfold ppGap directedGap
  rw [U.ppVolume_correction ht hw h v d L (joinRows 1 T), U.ppVolume_correction ht hw h v d E B,
    Fintype.card_sum,Nat.cast_add,add_comm i₀ j₀]
  ring

include hd in
theorem directedGap_le_ppGap :
    U.directedGap ht hw h v d D E A B ≤ U.ppGap ht hw h v D E A B := by
  rw [U.ppGap_correction ht hw h v d D E A B]
  refine le_add_of_nonneg_right (mul_nonneg (Placement.excess_bounds F hw hd h).1 ?_)
  unfold weight
  linarith only [log_increment (Nat.cast_nonneg (α:=ℝ) (Fintype.card J))
    (Nat.cast_nonneg (α:=ℝ) (Fintype.card I)) (Nat.cast_nonneg (α:=ℝ) (Fintype.card V))]

include hd ha hb in
theorem ppGap_nonneg : 0 ≤ U.ppGap ht hw h v D E A B :=
  (sub_nonneg.mpr (U.presented_le_join ht hw hd h v 1 D E A B ha hb)).trans
    (U.directedGap_le_ppGap ht hw hd h v 1 D E A B)

end
end ZilberPink.Spectrum.Adelic.Evaluation
