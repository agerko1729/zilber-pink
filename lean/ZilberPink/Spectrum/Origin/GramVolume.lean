import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Order
import ZilberPink.Spectrum.Presentations.Generators
import ZilberPink.Spectrum.Presentations.Rows

/-!
# Orthonormal rows at the origin

A matrix with orthonormal rows and a shared label of its row
dimension give each other by contractions at the column site.
All factors at the origin can be grouped at that site. See §B3
of OpenAI, *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Adelic.Evaluation
open Matrix Operator NumberField Filter
open scoped Topology Matrix.Norms.L2Operator
noncomputable section

variable {I J X : Type} [Fintype I] [Fintype J] [Fintype X]

private def table (A : Matrix I J ℂ) : Raw Bool ℂ where
  site := Bool.rec I J
  finite := Bool.rec (inferInstance : Fintype I) (inferInstance : Fintype J)
  val x := A (x false) (x true)

private theorem column_bounds [DecidableEq I] [Nonempty I] (A : Matrix I J ℂ)
    (hA : A*Aᴴ = 1) : ComplexBound Aᵀ 1 ∧ ComplexBound (Aᴴ)ᵀ 1 := by
  classical
  have he : (Aᵀ)ᴴ * Aᵀ = 1 := by
    change (Aᴴ)ᵀ * Aᵀ = 1
    rw [← transpose_mul,hA,transpose_one]
  have hn := l2_opNorm_conjTranspose_mul_self Aᵀ
  rw [he,norm_one] at hn
  have h : ‖Aᵀ‖ ≤ 1 := by nlinarith only [hn]
  constructor
  · exact (complexBound_iff _ zero_le_one).mpr h
  apply (complexBound_iff _ zero_le_one).mpr
  change ‖(Aᵀ)ᴴ‖ ≤ 1
  rwa [l2_opNorm_conjTranspose]

open private diagonal_bool from ZilberPink.Spectrum.Splitting in
private theorem table_one [DecidableEq I] :
    (table (1 : Matrix I I ℂ)).Relabel (Raw.diagonal (Fintype.card I)) := by
  let e := Fintype.equivFin I
  refine ⟨Bool.rec e e,fun x => ?_⟩
  rw [diagonal_bool]
  let a : I := x false
  let b : I := x true
  change (1 : Matrix I I ℂ) a b = if e a = e b then 1 else 0
  simp [Matrix.one_apply]

variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ} (U : Evaluation F τ)
    (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C) (hd : ∀ a b, W (Config.pair a b) = dist a b)

private theorem table_bound [DecidableEq I] (c : ℂ) (v : InfinitePlace K)
    (A : Matrix I J ℂ) (B : Matrix J X ℂ) (h : ComplexBound Bᵀ 1) :
    U.complexPrice ht hw (Config.pair c 0) v (table (A*B)) ≤
      U.complexPrice ht hw (Config.pair c 0) v (table A) := by
  let M : ∀ i, (table (A*B)).site i → (table A).site i → ℂ :=
    Bool.rec (1 : Matrix I I ℂ) Bᵀ
  have hb (i : Bool) : ComplexBound (M i) 1 := by
    cases i
    · change ComplexBound (1 : Matrix I I ℂ) 1
      intro u
      change ∑ i, ‖((1 : Matrix I I ℂ).mulVec u) i‖^2 ≤ _
      simp
    exact h
  have he (y : (table (A*B)).Index) :
      (table (A*B)).val y = ∑ x, (∏ i, M i (y i) (x i)) * (table A).val x := by
    rw [← (table A).matrixIndex.sum_comp,Fintype.sum_prod_type]
    simp only [Fintype.prod_bool]
    let a : I := y false
    let b : X := y true
    change (A*B) a b = ∑ i : I, ∑ j : J, B j b * (1 : Matrix I I ℂ) a i * A i j
    rw [Finset.sum_comm]
    simp [Matrix.mul_apply,Matrix.one_apply,mul_ite,mul_comm]
  simpa using U.complex_operators ht hw (Config.pair c 0) v (table A) (table (A*B)) M he
    (fun _ => 1) (fun _ => zero_le_one) hb

variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    (D : κ → Type) [∀ j, Fintype (D j)] (v : InfinitePlace K) (A : Matrix I (∀ j, D j) ℂ)

omit [Nonempty κ] in
private theorem group_rows :
    (Raw.merge Option.isSome (Raw.rows D A)).Relabel (table A) := by
  let Y := Raw.merge Option.isSome (Raw.rows D A)
  let l : Y.site false ≃ I :=
    { toFun x := x ⟨none,rfl⟩
      invFun := by rintro i ⟨_ | k,hk⟩; exact i; cases hk
      left_inv := by intro x; funext k; rcases k with ⟨_ | k,hk⟩; rfl; cases hk
      right_inv _ := rfl }
  let r : Y.site true ≃ (∀ j, D j) :=
    { toFun x i := x ⟨some i,rfl⟩
      invFun := by rintro j ⟨_ | k,hk⟩; cases hk; exact j k
      left_inv := by intro x; funext k; rcases k with ⟨_ | k,hk⟩; cases hk; rfl
      right_inv _ := rfl }
  exact ⟨Bool.rec l r,fun _ => rfl⟩

local notation "Z" => Placement.plane (fun _ : κ => 0)

include hd in
theorem hubLog_coisometry [DecidableEq I] (hA : A * Aᴴ = 1) {a : ℝ} (ha : 0 ≤ a) :
    U.hubLog ht hw Z v (Raw.rows D A) a = 0 := by
  unfold hubLog
  rcases isEmpty_or_nonempty I with hi | hi
  · have he : (Raw.rows D A).val = 0 := funext fun x => (hi.false (x none)).elim
    rw [(U.complex_zero ht hw _ v _).mpr he]
    change Real.log 0 - (a+τ/2)*Real.log (Fintype.card I) = 0
    simp
  let C := Config.pair (a : ℂ) 0
  have he : ((Z).config a).point = C.point ∘ Option.isSome := by
    funext i; cases i <;> rfl
  rw [U.complex_place ht hw C v Option.isSome he, U.complex_relabel ht hw C v (group_rows D A)]
  obtain ⟨hb,hc⟩ := column_bounds A hA
  have h₁ := U.table_bound ht hw a v (1 : Matrix I I ℂ) A hb
  have h₂ := U.table_bound ht hw a v A Aᴴ hc
  rw [Matrix.one_mul] at h₁
  rw [hA] at h₂
  rw [le_antisymm h₁ h₂, U.complex_relabel ht hw C v table_one,
    U.complex_diagonal ht hw C v _ Fintype.card_pos,Real.log_rpow (by positivity)]
  change (W (Config.pair (a:ℂ) 0) + τ/2)*Real.log (Fintype.card I) -
    (a+τ/2)*Real.log (Fintype.card I) = 0
  simp [hd,abs_of_nonneg ha]

include hd in
theorem hubVolume_coisometry [DecidableEq I] (hA : A * Aᴴ = 1) :
    U.hubVolume ht hw Z v (Raw.rows D A) = 0 := by
  have h : Tendsto (U.hubLog ht hw Z v (Raw.rows D A)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop 0).mono fun _ ha =>
      (U.hubLog_coisometry ht hw hd D v A hA ha).symm)
  exact h.limUnder_eq

include hd in
/-- Moving column factors of dimension one does not change the volume. -/
theorem hubVolume_rows_move_trivial (h k : κ → ℝ)
    (hk : ∀ j, h j = k j ∨ Fintype.card (D j) = 1) :
    U.hubVolume ht hw (Placement.plane h) v (Raw.rows D A) =
      U.hubVolume ht hw (Placement.plane k) v (Raw.rows D A) := by
  unfold hubVolume
  apply congrArg (limUnder atTop)
  funext a
  let x := (Placement.plane h).site a
  let y := (Placement.plane k).site a
  let T := Raw.rows D A
  have he : ∑ i, dist (x i) (y i) * Real.log (Fintype.card (T.site i)) = 0 := by
    apply Finset.sum_eq_zero
    rintro (_ | j) _
    · rw [show x none = y none from rfl,dist_self,zero_mul]
    rcases hk j with hj | hj
    · rw [show x (some j) = y (some j) from congrArg (Complex.mk 0) hj,dist_self,zero_mul]
    change _ * Real.log (Fintype.card (D j)) = 0
    simp [hj]
  have h₁ := U.complex_move ht hw v hd y x T
  have h₂ := U.complex_move ht hw v hd x y T
  simp only [dist_comm (y _) (x _)] at h₂
  rw [he,Real.exp_zero,mul_one] at h₁ h₂
  exact congrArg (fun p => Real.log p - (a+τ/2)*Real.log (Fintype.card I)) (le_antisymm h₁ h₂)

include hd in
private theorem log_move_le (h k : κ → ℝ) (a : ℝ) (hA : (Raw.rows D A).val ≠ 0) :
    U.hubLog ht hw (Placement.plane h) v (Raw.rows D A) a -
      U.hubLog ht hw (Placement.plane k) v (Raw.rows D A) a ≤
      ∑ j, |h j - k j| * Real.log (Fintype.card (D j)) := by
  let x := (Placement.plane h).site a
  let y := (Placement.plane k).site a
  let T := Raw.rows D A
  have he : ∑ i, dist (x i) (y i) * Real.log (Fintype.card (T.site i)) =
      ∑ j, |h j - k j| * Real.log (Fintype.card (D j)) := by
    rw [Fintype.sum_option,show x none = y none from rfl,dist_self,zero_mul,zero_add]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : dist (x (some j)) (y (some j)) = |h j - k j| := by
      rw [dist_eq_norm,Complex.norm_def]
      change Real.sqrt ((0-0)*(0-0)+(h j-k j)*(h j-k j)) = _
      simp [← pow_two,Real.sqrt_sq_eq_abs]
    rw [hj]
    rfl
  have hb := U.complex_move ht hw v hd y x T
  rw [he] at hb
  have hl := Real.log_le_log (U.complex_pos ht hw (Config.of x) v hA) hb
  rw [Real.log_mul (U.complex_pos ht hw (Config.of y) v hA).ne' (Real.exp_ne_zero _),
    Real.log_exp] at hl
  unfold hubLog
  rw [sub_sub_sub_cancel_right,sub_le_iff_le_add']
  exact hl

include hd in
/-- Changing the heights costs at most the total movement weighted by
the logarithmic dimension of each column factor. -/
theorem hubVolume_rows_move (h k : κ → ℝ) (hA : Presentation.Full A) :
    |U.hubVolume ht hw (Placement.plane h) v (Raw.rows D A) -
      U.hubVolume ht hw (Placement.plane k) v (Raw.rows D A)| ≤
      ∑ j, |h j - k j| * Real.log (Fintype.card (D j)) := by
  rcases isEmpty_or_nonempty I with hi | hi
  · have hz : (Raw.rows D A).val = 0 := funext fun x => (hi.false (x none)).elim
    have he : U.hubLog ht hw (Placement.plane h) v (Raw.rows D A) =
        U.hubLog ht hw (Placement.plane k) v (Raw.rows D A) := by
      funext a
      rw [hubLog,hubLog,(U.complex_zero ht hw _ v _).mpr hz,(U.complex_zero ht hw _ v _).mpr hz]
    rw [hubVolume,hubVolume,he,sub_self,abs_zero]
    exact Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (Real.log_natCast_nonneg _)
  have hx := Raw.rows_ne_of_rank D A hA
  have hc (u : κ → ℝ) := U.fullRank_limit ht hw hd u v (Raw.rows D A) hx
    ((Raw.rows_hubRank D A).trans hA)
  refine le_of_tendsto' (((hc h).sub (hc k)).abs) fun a => ?_
  rw [abs_sub_le_iff]
  refine ⟨U.log_move_le ht hw hd D v A h k a hx,?_⟩
  simpa only [abs_sub_comm (k _) (h _)] using U.log_move_le ht hw hd D v A k h a hx

end
end ZilberPink.Spectrum.Adelic.Evaluation

/-!
## Volume at the origin from the row Gram matrix

At zero height an orthonormal system of rows has volume zero.
A change of row basis then prices any full system via the
determinant of its Gram matrix. See §§B1 and B3 of OpenAI,
*Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Origin
open Matrix Presentation
open scoped ComplexOrder MatrixOrder
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
    (A : Matrix I J ℂ)

theorem det_gram_ne (h : Full A) : (A*Aᴴ).det ≠ 0 := by
  have hf : Full (A*Aᴴ) := (rank_self_mul_conjTranspose A).trans h
  exact isUnit_iff_ne_zero.mp ((isUnit_iff_isUnit_det _).mp
    (mulVec_surjective_iff_isUnit.mp ((full_iff_surjective _).mp hf)))

theorem decouple (h : Full A) :
    ∃ (G : Matrix I I ℂ) (B : Matrix I J ℂ),
      G.det ≠ 0 ∧ B*Bᴴ = 1 ∧ G*B = A ∧ Real.log ‖(A*Aᴴ).det‖ = 2*Real.log ‖G.det‖ := by
  obtain ⟨G,hg⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp (posSemidef_self_mul_conjTranspose A).nonneg
  rw [star_eq_conjTranspose] at hg
  have h₁ := det_gram_ne A h
  rw [hg,det_mul] at h₁
  have hG := left_ne_zero_of_mul h₁
  have hU := isUnit_iff_ne_zero.mpr hG
  refine ⟨G,G⁻¹*A,hG,?_,?_,?_⟩
  · rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc A,hg,← mul_assoc,← mul_assoc,
      nonsing_inv_mul _ hU,one_mul,← conjTranspose_mul,nonsing_inv_mul _ hU,conjTranspose_one]
  · rw [← Matrix.mul_assoc,mul_nonsing_inv _ hU,Matrix.one_mul]
  · rw [hg,det_mul,det_conjTranspose,norm_mul,norm_star,← pow_two,Real.log_pow]
    norm_num

end
end ZilberPink.Spectrum.Origin

namespace ZilberPink.Spectrum.Adelic.Evaluation
open Matrix NumberField Presentation
open scoped ComplexOrder
noncomputable section
variable {K : Type} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {w : Config ℂ → ℝ} {F : ModularFamily K w} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ w C)
    (hd : ∀ a b, w (Config.pair a b) = dist a b)
    {κ I : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype I] [DecidableEq I]
    (D : κ → Type) [∀ j, Fintype (D j)] (v : InfinitePlace K)
local notation "L" => U.hubVolume ht hw (Placement.plane (fun _ : κ => 0)) v

include hd in
theorem origin_volume (A : Matrix I (∀ j, D j) ℂ) (hA : Full A) :
    Fintype.card I * L (Raw.rows D A) = τ/2 * Real.log ‖(A*Aᴴ).det‖ := by
  rcases isEmpty_or_nonempty I with he|he
  · haveI := he
    rw [show A*Aᴴ = 1 from Subsingleton.elim _ _]
    simp
  haveI := he
  obtain ⟨G,B,hg,hb,heq,hm⟩ := Origin.decouple A hA
  have hf : B.rank = Fintype.card I := by rw [← rank_self_mul_conjTranspose B,hb,rank_one]
  have hne := (Raw.rows_zero_iff D B).not.mp (Raw.rows_ne_of_rank D B hf)
  rw [hm,← heq,U.hubVolume_rows_mul ht hw hd _ D v G B hg hne hf,
    U.hubVolume_coisometry ht hw hd D v B hb]
  have hn : (Fintype.card I:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  field_simp
  ring

omit [DecidableEq I] in
/-- When there are no equations the original price is a single total. -/
theorem ppVolume_no_equations {J : Type} [Fintype J] [IsEmpty J]
    (A : Matrix (J ⊕ I) (∀ j, D j) ℂ) (h : κ → ℝ) :
    U.ppVolume ht hw h v D A = Fintype.card I *
      U.hubVolume ht hw (Placement.plane h) v (Raw.rows D (A.submatrix Sum.inr id)) := by
  let e : I ≃ J ⊕ I :=
    { toFun := Sum.inr, invFun := Sum.elim isEmptyElim id,
      left_inv := fun _ => rfl, right_inv := fun x => by
        cases x with
        | inl j => exact isEmptyElim j
        | inr i => rfl }
  change Fintype.card (J ⊕ I) * _ - (Fintype.card J:ℝ)*_ = _*
    U.hubVolume _ _ _ _ (Raw.rows D (A.submatrix e id))
  rw [U.hubVolume_rows_submatrix ht hw h D v A e,← Fintype.card_congr e,
    show Fintype.card J = 0 from Fintype.card_eq_zero,
    Nat.cast_zero,zero_mul,sub_zero]

end
end ZilberPink.Spectrum.Adelic.Evaluation
