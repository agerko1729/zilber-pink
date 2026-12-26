import ZilberPink.Spectrum.Products.Slice

/-!
# Two contractions on the cloud

The norm of the sum of two product contractions is at most two.
Paying for its kernel by a shared cloud bit avoids an extra
temperature cost per site.
-/

namespace ZilberPink.Spectrum.Presentation.Data
open Tensor Adelic Adelic.Operator Filter
open scoped Topology
noncomputable section

private theorem bound_add {K : Type} [Field K] [NumberField K] [Scaling K]
    (v : NumberField.InfinitePlace K) {I : Type} [Fintype I]
    (M N : I → I → K) (hM : Bound (.inl v) M 1) (hN : Bound (.inl v) N 1) :
    Bound (.inl v) (M+N) 2 := by
  intro f
  have he (y) : act (M+N) f y = act M f y + act N f y := by
    simp [act,add_mul,Finset.sum_add_distrib]
  have hp (x y : ℂ) : ‖x+y‖^2 ≤ 2*(‖x‖^2 + ‖y‖^2) := by
    have h := pow_le_pow_left₀ (norm_nonneg (x+y)) (norm_add_le x y) 2
    nlinarith only [h,sq_nonneg (‖x‖-‖y‖)]
  have h := Finset.sum_le_sum (s:=Finset.univ) fun y _ => hp (v.embedding (act M f y)) (v.embedding (act N f y))
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at h
  simp_rw [he,map_add]
  linarith only [h,hM f,hN f]

variable (P : Data) {I : Type} [Fintype I] {D : P.κ → Type} [∀ j, Fintype (D j)]
    (A : Matrix I (∀ i, D i) ℂ) (M : Fin 2 → ∀ j, Matrix (D j) (D j) P.K)
    (hm : ∀ k j, Bound (.inl P.place) (M k j) 1)
local notation "Z" => Raw.cloudSum D D A (fun k j => Matrix.map (M k j) P.place.embedding)
local notation "X" => Raw.rows D A
local notation "Y" => Raw.rows D Z
local notation "c" => ((∑ j, |P.h j|) + P.τ)*Real.log 2
include hm

private theorem price_double (a : ℝ) :
    let C := (Placement.plane P.h).config a
    P.eval.complexPrice P.positive P.nonneg C P.place Y ≤
      P.eval.complexPrice P.positive P.nonneg C P.place X * Real.exp c := by
  classical
  let C := (Placement.plane P.h).config a
  let m (k : Fin 2) : ∀ j, (X).site j → (X).site j → P.K :=
    Option.rec (fun r t => if t = r then 1 else 0) (M k)
  let N := tensor (m 0) + tensor (m 1)
  have hn (k : Fin 2) : Bound (.inl P.place) (tensor (m k)) 1 := by
    have he (j) : Bound (.inl P.place) (m k j) 1 := by
      cases j with
      | none => exact bound_equiv (Equiv.refl _) (fun u y => by simp [m,act])
      | some j => exact hm k j
    simpa using tensor_bound (m k) (fun _ => 1) (fun _ => zero_le_one) he
  have hY : (Y).val = act (fun y x => P.place.embedding (N y x)) (X).val := by
    funext y
    let e : I × (∀ i, D i) ≃ (X).Index := (Equiv.piOptionEquivProd (β:=(X).site)).symm
    have hN (x) : N y x = ∑ k, tensor (m k) y x := by rw [Fin.sum_univ_two]; rfl
    change _ = ∑ x, P.place.embedding (N y x) * (X).val x
    simp_rw [hN,map_sum,Finset.sum_mul]
    rw [Finset.sum_comm]
    change (∑ k, ∑ x, (∏ j, P.place.embedding (M k j (y (some j)) (x j))) * A (y none) x) = _
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← e.sum_comp,Fintype.sum_prod_type]
    simp only [tensor,Fintype.prod_option,map_mul,map_prod]
    let i : I := y none
    change _ = ∑ r : I, ∑ t : ∀ j, D j, P.place.embedding (if r = i then 1 else 0) *
      (∏ j, P.place.embedding (M k j (y (some j)) (t j))) * A r t
    simp only [apply_ite P.place.embedding,map_one,map_zero,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq',Finset.mem_univ,↓reduceIte]
    rfl
  let R := (Raw.diagonal 2 : Raw P.κ P.K).pad
  let K := kernel X Y N
  have hr : K.Restr R := by
    let f : ∀ j, K.site j → R.site j → P.K :=
      Option.rec (fun z _ => m 0 none z.1 z.2) (fun j z k => M k j z.1 z.2)
    refine ⟨f,fun z => ?_⟩
    let e := (Equiv.piOptionEquivProd (β:=R.site)).symm
    let l (j : P.κ) (k : Fin 2) := M k j (z (some j)).1 (z (some j)).2
    let t := m 0 none (z none).1 (z none).2
    rw [← e.sum_comp,Fintype.sum_prod_type]
    simp only [Fintype.prod_option]
    change _ = ∑ _ : Unit, ∑ w : P.κ → Fin 2,
      (t * ∏ j, l j (w j)) * (Raw.diagonal 2 : Raw P.κ P.K).val w
    rw [Fintype.sum_unique]
    simp only [mul_assoc,← Finset.mul_sum]
    change _ = t * (Raw.diagonal 2 : Raw P.κ P.K).eval l
    rw [Raw.eval_diagonal,Fin.sum_univ_two,mul_add]
    unfold K kernel N
    simp only [Pi.add_apply,tensor,Fintype.prod_option]
    rfl
  have hR : P.family.prices C (ofRaw K) ≤ (∑ j, |P.h j|)*Real.log 2 := by
    have hh := P.family.transport P.nonneg R ((Placement.plane P.h).site a) (fun _ => 0)
    rw [P.family.coincident P.pair,sub_zero] at hh
    have hle := log_mono (P.family.eval C) (fun _ _ h => P.family.mono C _ _ (blocked_of_le h)) (restricts.mpr hr)
    refine (mul_le_mul_of_nonneg_left hle (P.nonneg C)).trans ((le_of_abs_le hh).trans_eq ?_)
    simp only [P.pair,Fintype.sum_option]
    change dist (a:ℂ) 0 * Real.log (Fintype.card Unit) +
      (∑ j, dist (⟨0,P.h j⟩:ℂ) 0 * Real.log (Fintype.card (Fin 2))) = _
    simp [dist_zero_right,Complex.norm_def,Complex.normSq_apply,← pow_two,Real.sqrt_sq_eq_abs,Finset.sum_mul]
  have hb := P.eval.complex_kernel_bound P.positive P.nonneg C P.place X Y N hY (by norm_num)
    (bound_add P.place _ _ (hn 0) (hn 1))
  rw [Real.rpow_def_of_pos (by norm_num),mul_assoc,← Real.exp_add] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hR]))
    (P.eval.complex_nonneg P.positive P.nonneg C P.place X))

theorem rowTotal_double (d : ℝ) (ha : Full A) (hz : Full Z) :
    P.eval.rowTotal P.positive P.nonneg P.h P.place d D Z ≤
      P.eval.rowTotal P.positive P.nonneg P.h P.place d D A + (Fintype.card I:ℝ)*c := by
  cases isEmpty_or_nonempty I
  · simp [P.eval.rowTotal_empty]
  have hx := Raw.rows_ne_of_rank D A ha
  have hy := Raw.rows_ne_of_rank D _ hz
  have hl : P.eval.hubVolume P.positive P.nonneg (Placement.plane P.h) P.place Y ≤
      P.eval.hubVolume P.positive P.nonneg (Placement.plane P.h) P.place X + c := by
    refine le_of_tendsto_of_tendsto
      (P.eval.fullRank_limit P.positive P.nonneg P.pair P.h P.place Y hy ((Raw.rows_hubRank _ _).trans hz))
      ((P.eval.fullRank_limit P.positive P.nonneg P.pair P.h P.place X hx ((Raw.rows_hubRank _ _).trans ha)).add_const _) ?_
    refine Eventually.of_forall fun a => ?_
    let C := (Placement.plane P.h).config a
    have hh := Real.log_le_log (P.eval.complex_pos P.positive P.nonneg C P.place hy) (price_double P A M hm a)
    rw [Real.log_mul (P.eval.complex_pos P.positive P.nonneg C P.place hx).ne' (Real.exp_ne_zero _),Real.log_exp] at hh
    change Real.log (P.eval.complexPrice P.positive P.nonneg C P.place Y) - (a+P.τ/2)*Real.log (Fintype.card I) ≤
      Real.log (P.eval.complexPrice P.positive P.nonneg C P.place X) - (a+P.τ/2)*Real.log (Fintype.card I) + _
    linarith only [hh]
  unfold Evaluation.rowTotal Evaluation.total
  rw [show Evaluation.rowSize Y = Evaluation.rowSize X from rfl,
    show Evaluation.rowSize X = (Fintype.card I:ℝ) from rfl]
  linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) (Fintype.card I))]

end
end ZilberPink.Spectrum.Presentation.Data

/-!
## Diminishing gains for subsets of rows

Condition on additional equations, without changing the output rows.
The identity witnesses inclusion, and the shear on two tagged copies
is a sum of two product contractions. See §§B2 and B4 of OpenAI,
*Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation.Data
open Adelic.Operator Matrix Raw
noncomputable section
variable (P : Data) {D : P.κ → Type} [∀ i, Fintype (D i)] {I J V : Type}
    [Fintype I] [Fintype J] [Fintype V]
local notation "D₂" => (fun j => D j ⊕ D j)
local notation "cost" => ((∑ j, |P.h j|) + P.τ)*Real.log 2
local notation "𝒱" => P.eval.rowTotal P.positive P.nonneg P.h P.place
local notation "q" => P.eval.presented P.positive P.nonneg P.h P.place

open Classical in
private theorem copy_cost (d : ℝ) (A : Matrix I (∀ j, D j ⊕ D j) ℂ) (hA : Full A)
    (B : Matrix I (∀ j, D j ⊕ D j) ℂ) (hB : Full B)
    (he : B = cloudSum D₂ D₂ A (shearMap D D (fun (_ : Fin 1) _ => 1))) :
    𝒱 d D₂ B ≤ 𝒱 d D₂ A + Fintype.card I * cost := by
  let M : Fin 2 → ∀ j, Matrix (D j ⊕ D j) (D j ⊕ D j) P.K :=
    Fin.cases (fun _ => 1) (fun _ _ => fromBlocks 0 1 0 0)
  have hm : (fun k j => (M k j).map P.place.embedding) =
      shearMap D D (fun (_ : Fin 1) _ => 1) := by
    funext k j
    induction k using Fin.cases with
    | zero => ext; simp [M,shearMap,one_apply,apply_ite]
    | succ _ => ext (i|i) (t|t) <;> simp [M,shearMap,one_apply,apply_ite]
  have hb (k j) : Bound (.inl P.place) (M k j) 1 := by
    intro u
    have hx (y) : P.place.embedding (act (M k j) u y) =
        act (shearMap D D (fun (_ : Fin 1) _ => 1) k j) (P.place.embedding ∘ u) y := by
      rw [← hm]
      simp [act]
    simp_rw [hx]
    apply shearMap_bound D D _ (fun _ => 1) (fun _ => le_rfl) _ k j (P.place.embedding ∘ u)
    intro _ i z
    simp [act,one_apply,ite_mul]
  rw [← hm] at he
  subst B
  exact P.rowTotal_double A M hb d hA hB

private theorem condition_rows (d : ℝ) (A : Matrix (I ⊕ V) (∀ j, D j) ℂ)
    (B : Matrix (J ⊕ V) (∀ j, D j) ℂ) (ha : Full A) (hb : Full B) (e : J → I)
    (he : B = A.submatrix (Sum.map e id) id) :
    q d D A ≤ q d D B + (Fintype.card (I ⊕ (J ⊕ V))) * cost := by
  classical
  let H : Matrix (J ⊕ V) I ℂ := fromRows (fun j i => if i = e j then 1 else 0) 0
  let M : Fin 1 → ∀ j, Matrix (D j) (D j) ℂ := fun _ _ => 1
  have hm : cloudSum D D B M = H * equations A + fromRows 0 (A.submatrix Sum.inr id) := by
    have h : cloudSum D D B M = B := by
      ext i x
      simp [cloudSum,M,one_apply,Fintype.prod_boole,← funext_iff,ite_mul]
    rw [h,he]
    ext (j|v) x <;> simp [H,Matrix.mul_apply,equations,ite_mul]
  let T := Presentation.pair D D A B
  let G := fromBlocks (1 : Matrix I I ℂ) 0 H (1 : Matrix (J ⊕ V) (J ⊕ V) ℂ)
  let R := (joinRows 1 T).submatrix (Equiv.sumAssoc I J V).symm id
  have hg : G.det = 1 := by rw [show G = fromBlocks 1 0 H 1 from rfl,det_fromBlocks_zero₁₂]; simp
  have hr : Full R := (((Full.pair D D ha hb).mix 1).equations).submatrix (Equiv.sumAssoc I J V).symm.injective
  have hf : Full (G*R) := hr.basis 1 H 1 (by simp) (by simp)
  have hl := copy_cost P d _ (Full.pair D D ha.equations hb) _ hf (join_shear D D A B H M hm)
  rw [P.eval.rowTotal_mul P.positive P.nonneg P.pair _ _ _ _ _ _ (hg.trans_ne one_ne_zero) hr,
    hg,norm_one,Real.log_one,mul_zero,add_zero] at hl
  unfold R T at hl
  rw [P.eval.rowTotal_submatrix,P.eval.rowTotal_pair P.positive P.nonneg P.pair _ _ _ _ _ _ _ ha.equations hb] at hl
  have hq := le_trans (le_max_left _ _) (P.eval.presented_bounds P.positive P.nonneg P.pair P.h P.place d D D A B ha hb).1
  unfold Adelic.Evaluation.presented at hq ⊢
  rw [equations_join,P.eval.rowTotal_pair P.positive P.nonneg P.pair _ _ _ _ _ _ _ ha.equations hb.equations] at hq
  linarith only [hq,hl]

variable {L : Type} [Fintype L] (A : Matrix L (∀ j, D j) ℂ)

private def corrected (s : Finset L) :=
  𝒱 (Fintype.card L) D (A.submatrix (Subtype.val : s → L) id)

private theorem corrected_bound (s : Finset L) :
    P.slice A s ≤ P.corrected A s ∧
      P.corrected A s ≤ P.slice A s + (Fintype.card L:ℝ)*(∑ j, |P.h j|) := by
  let m := (Fintype.card s:ℝ)
  let d := (Fintype.card L:ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hd : m ≤ d := Nat.cast_le.mpr (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)
  have he : 0 ≤ m*(Real.log d - Real.log m) ∧ m*(Real.log d - Real.log m) ≤ d := by
    rcases hm.eq_or_lt with h0 | hp
    · rw [← h0,zero_mul]
      exact ⟨le_rfl,hm.trans hd⟩
    refine ⟨mul_nonneg hm (sub_nonneg.mpr (Real.log_le_log hp hd)),?_⟩
    rw [← Real.log_div (hp.trans_le hd).ne' hp.ne']
    exact (mul_le_mul_of_nonneg_left (Real.log_le_self (div_nonneg (hm.trans hd) hm)) hm).trans_eq
      (mul_div_cancel₀ _ hp.ne')
  obtain ⟨hx,hy⟩ := Placement.excess_bounds P.family P.nonneg P.pair P.h
  have hh : P.corrected A s = P.slice A s + Placement.excess P.width P.h * (m*(Real.log d - Real.log m)) := by
    change P.slice A s - Placement.excess P.width P.h*m*(Real.log m - Real.log d) = _
    ring
  rw [hh]
  exact ⟨le_add_of_nonneg_right (mul_nonneg hx he.1),
    add_le_add_right ((mul_le_mul hy he.2 he.1 (hx.trans hy)).trans_eq (mul_comm ..)) _⟩

variable [DecidableEq L]

private def block (s t : Finset L) := A.submatrix (Sum.elim (Subtype.val : s → L) (Subtype.val : t → L)) id

private theorem block_split (hA : Full A) (s t : Finset L) (hd : Disjoint s t) :
    Full (P.block A s t) ∧ q (Fintype.card L) D (P.block A s t) =
      P.corrected A (s ∪ t) - P.corrected A s := by
  let e : (↥s ⊕ ↥t) ≃ ↥(s ∪ t) :=
    (Equiv.Set.union (s:=(s:Set L)) (t:=(t:Set L)) (Finset.disjoint_coe.mpr hd)).symm.trans
      (Equiv.setCongr (Finset.coe_union ..).symm)
  let R := A.submatrix (Subtype.val : ↥(s ∪ t) → L) id
  have he : P.block A s t = R.submatrix e id := by ext (i|i) x <;> rfl
  refine ⟨he.symm ▸ (hA.submatrix Subtype.val_injective).submatrix e.injective, ?_⟩
  change 𝒱 (Fintype.card L) D (P.block A s t) - P.corrected A s = _
  rw [he,P.eval.rowTotal_submatrix]
  rfl

theorem slice_submod (hA : Full A) (s t : Finset L) :
    P.slice A (s ∪ t) + P.slice A (s ∩ t) ≤
      P.slice A s + P.slice A t + 4 * Fintype.card L * (P.τ + ∑ j, |P.h j|) := by
  let v := t \ s
  let r := s ∩ t
  have hs : Disjoint s v := by simp [v,Finset.disjoint_left]; tauto
  have hu : s ∪ v = s ∪ t := by ext; simp [v]
  have ht : r ∪ v = t := by ext; simp [v,r]; tauto
  obtain ⟨hx,hx'⟩ := block_split P A hA s v hs
  obtain ⟨hy,hy'⟩ := block_split P A hA r v (hs.mono_left Finset.inter_subset_left)
  let e (i : r) : s := ⟨i.val, (Finset.mem_inter.mp i.property).1⟩
  have he : P.block A r v = (P.block A s v).submatrix (Sum.map e id) id := by
    ext (i|i) x <;> rfl
  have hc := condition_rows P (Fintype.card L) _ _ hx hy e he
  rw [hx',hy',hu,ht] at hc
  have hm : (Fintype.card (↥s ⊕ (↥r ⊕ ↥v)) : ℝ) ≤ 2*Fintype.card L := by
    have hl : s.card + v.card ≤ Fintype.card L := by
      rw [← Finset.card_union_of_disjoint hs]
      exact Finset.card_le_univ _
    have hr := Finset.card_le_univ r
    simp only [Fintype.card_sum,Fintype.card_coe]
    exact_mod_cast (show s.card + (r.card + v.card) ≤ 2*Fintype.card L by omega)
  have hp := P.positive
  have hb : 0 ≤ cost := by positivity
  have hk : cost ≤ P.τ + ∑ j, |P.h j| := by
    have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
    exact (mul_le_of_le_one_right (by positivity) (by linarith)).trans_eq (add_comm ..)
  have hf := mul_le_mul hm hk hb (by positivity)
  change P.slice A (s ∪ t) + P.slice A r ≤ _
  linarith only [hc,hf,(corrected_bound P A (s ∪ t)).1,(corrected_bound P A r).1,
    (corrected_bound P A s).2,(corrected_bound P A t).2,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card L)) hp.le]

end
end ZilberPink.Spectrum.Presentation.Data
