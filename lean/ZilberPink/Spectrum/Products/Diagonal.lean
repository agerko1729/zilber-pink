import ZilberPink.Spectrum.Origin.GramVolume
import ZilberPink.Spectrum.Products.Channel

/-!
# Diagonal blocks of a triangular array

Use independent unit phases on the two legs and the disk
maximum principle. The other legs are arbitrary. This is the
suppression step of OpenAI, *Adelic comparison*, §B4.
-/

namespace ZilberPink.Spectrum.Adelic.Evaluation
open NumberField
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C) (C : Config ℂ) (v : InfinitePlace K)
local notation "P" => U.complexPrice ht hw C v

theorem diagonal_blocks (X : Raw C.leg ℂ) (i j : C.leg)
    (a : X.site i → Bool) (b : X.site j → Bool)
    (he : ∀ x, a (x i) = true → b (x j) = false → X.val x = 0) :
    P (X.replace (fun x => if a (x i) = b (x j) then X.val x else 0)) ≤ P X := by
  let p (x : X.Index) := (if a (x i) = b (x j) then 1 else Polynomial.X) * Polynomial.C (X.val x)
  have hz : X.polynomial p 0 = X.replace (fun x => if a (x i) = b (x j) then X.val x else 0) := by
    apply congrArg X.replace
    funext x
    by_cases h : a (x i) = b (x j) <;> simp [p,h]
  rw [←hz]
  refine U.polynomial_max ht hw C v X p fun z hu => ?_
  let d x := if a x then z⁻¹ else 1
  let e x := if b x then z else 1
  have hd x : ‖d x‖ = 1 := by unfold d; split <;> simp [hu]
  have hb x : ‖e x‖ = 1 := by unfold e; split <;> simp [hu]
  let Y := X.replace (fun x => e (x j) * X.val x)
  have hr : X.polynomial p z = Y.replace (fun x => d (x i) * Y.val x) := by
    apply congrArg X.replace
    funext x
    change (p x).eval z = d (x i) * (e (x j) * X.val x)
    have hn := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
    cases h₁ : a (x i) <;> cases h₂ : b (x j) <;> simp [p,d,e,h₁,h₂,hn]
    all_goals first | exact mul_comm _ _ | simp [he x h₁ h₂]
  rw [hr,U.complex_unitRow ht hw C v Y i d hd]
  exact (U.complex_unitRow ht hw C v X j e hb).le

end
end ZilberPink.Spectrum.Adelic.Evaluation

/-!
## The projected channel

The first sector has zero upper-right block. Suppressing the
lower-left block leaves the identity wire and the product of
the two remaining row families. See §B4 of OpenAI, *Adelic
comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum
open Matrix NumberField
noncomputable section
variable {κ I J : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {D E : κ → Type} [∀ j, Fintype (D j)] [∀ j, Fintype (E j)]
local notation "A" => submatrix (1 : Matrix (I ⊕ J) (I ⊕ J) ℂ) Sum.inl id

namespace Complement
variable (B : Matrix J (∀ j, E j) ℂ) (N : Matrix (I ⊕ J) (∀ j, D j) ℂ)
local notation "X" => channel A B N

private def blocks := (X).replace (fun x =>
  if Sum.isLeft (x none) = Sum.isLeft (x (some none)) then (X).val x else 0)

omit [Fintype I] [Fintype J] [Nonempty κ] in
private theorem triangular (r l : I ⊕ J) (w : ∀ j, Output D E j)
    (hr : r.isLeft = true) (hl : l.isLeft = false) : channelVal A B N r l w = 0 := by
  rcases r with i | j
  · rcases l with k | q
    · cases hl
    simp [channelVal]
  cases hr

open private Raw.val_left Raw.val_right from ZilberPink.Spectrum.Tags in
private theorem blocks_relabel :
    ((bridge κ I).plus (spread B (N.submatrix Sum.inr id))).Relabel (blocks B N) := by
  let L := bridge κ I
  let R := spread B (N.submatrix Sum.inr id)
  let f : ∀ j, (L.plus R).site j ≃ (blocks B N).site j :=
    Option.rec (Equiv.refl _) (Option.rec (Equiv.refl _) fun _ => Equiv.refl _)
  refine ⟨f, ?_⟩
  intro x
  by_cases hl : ∃ y : L.Index, (fun j => Sum.inl (y j)) = x
  · obtain ⟨y,rfl⟩ := hl
    rw [Raw.val_left]
    let i : I := y none
    let k : I := y (some none)
    change (1 : Matrix I I ℂ) i k = channelVal A B N (.inl i) (.inl k) (fun _ => .inl ())
    rw [channel_left]
    simp [one_apply]
  by_cases hr : ∃ y : R.Index, (fun j => Sum.inr (y j)) = x
  · obtain ⟨y,rfl⟩ := hr
    rw [Raw.val_right]
    let i : J := y none
    let k : J := y (some none)
    let z : ∀ j, E j × D j := fun j => y (some (some j))
    change _ = channelVal A B N (.inr i) (.inr k) (fun j => .inr (z j))
    rw [channel_right]
    rfl
  have hx : (L.plus R).val x = 0 := by simp [Raw.plus,not_exists.mp hl,not_exists.mp hr]
  let r : I ⊕ J := x none
  let l : I ⊕ J := x (some none)
  let w : ∀ j, Output D E j := fun j => x (some (some j))
  change (L.plus R).val x = if r.isLeft = l.isLeft then channelVal A B N r l w else 0
  rw [hx]
  rcases h₁ : r with i|i <;> rcases h₂ : l with k|k
  · have hw : w ≠ (fun _ => .inl ()) := by
      intro he
      apply hl
      refine ⟨pack i k (fun _ => ()),funext fun j => ?_⟩
      rcases j with (_|_|j)
      · exact h₁.symm
      · exact h₂.symm
      exact (congrFun he j).symm
    simp [channelVal,hw]
  · rfl
  · rfl
  · have hw (z : ∀ j, E j × D j) : w ≠ (fun j => .inr (z j)) := by
      intro he
      apply hr
      refine ⟨pack i k z,funext fun j => ?_⟩
      rcases j with (_|_|j)
      · exact h₁.symm
      · exact h₂.symm
      exact (congrFun he j).symm
    simp [channelVal,hw]

end Complement

open Complement

theorem Adelic.Evaluation.diagonal_channel {K : Type*} [Field K] [NumberField K] [Scaling K]
    [IsTotallyComplex K] {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Adelic.Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    (h : κ → ℝ) (v : InfinitePlace K) (a : ℝ)
    (B : Matrix J (∀ j, E j) ℂ) (N : Matrix (I ⊕ J) (∀ j, D j) ℂ) :
    U.complexPrice ht hw (Config.of (Complement.sites h a)) v ((bridge κ I).plus (spread B (N.submatrix Sum.inr id))) ≤
      U.complexPrice ht hw (Config.of (Complement.sites h a)) v (channel A B N) := by
  let C := Config.of (Complement.sites h a)
  rw [U.complex_relabel ht hw C v (blocks_relabel B N)]
  exact U.diagonal_blocks ht hw C v (channel A B N) none (some none) Sum.isLeft Sum.isLeft
    (fun x => triangular B N (x none) (x (some none)) (fun j => x (some (some j))))

end
end ZilberPink.Spectrum

/-!
## A unitary change of coordinates on the left hub
-/

namespace ZilberPink.Spectrum.Complement
open Matrix Adelic
noncomputable section
variable {κ I J L : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [Fintype I] [Fintype J] [Fintype L] {D E : κ → Type}
    [∀ j, Fintype (D j)] [∀ j, Fintype (E j)]

variable (A : Matrix I L ℂ) (B : Matrix J (∀ j, E j) ℂ) (N : Matrix L (∀ j, D j) ℂ)

theorem channel_act (Z : Matrix L L ℂ) :
    (channel A B N).actRow (some none) Z = channel (A*Zᵀ) B (Z*N) := by
  classical
  apply congrArg (channel A B N).replace
  funext y
  obtain ⟨⟨r,l,w⟩,rfl⟩ := (grid (I ⊕ J) L (Output D E)).surjective y
  have hx (t : L) : Function.update (pack r l w) (some none) t = pack r t w := by
    funext j
    rcases j with (_|_|j) <;> simp [pack]
  trans ∑ t, Z l t * channelVal A B N r t w
  · refine Finset.sum_congr rfl fun t _ => ?_
    exact congrArg (fun x => Z l t * (channel A B N).val x) (hx t)
  change (∑ t, Z l t * channelVal A B N r t w) = channelVal (A*Zᵀ) B (Z*N) r l w
  by_cases hl : w = fun _ => .inl ()
  · rw [hl]
    simp_rw [channel_left]
    cases r <;> simp [Matrix.mul_apply,mul_comm]
  by_cases hr : ∃ z : ∀ k, E k × D k, w = fun k => .inr (z k)
  · obtain ⟨z,rfl⟩ := hr
    simp_rw [channel_right,Matrix.mul_apply,Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  simp_rw [channel_off _ _ _ r _ w hl (not_exists.mp hr),mul_zero,Finset.sum_const_zero]

end
end ZilberPink.Spectrum.Complement

namespace ZilberPink.Spectrum.Adelic.Evaluation
open Matrix Complement NumberField
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (h : κ → ℝ) (v : InfinitePlace K) (a : ℝ)
    {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Nonempty (I ⊕ J)]
    {D E : κ → Type} [∀ j, Fintype (D j)] [∀ j, Fintype (E j)]
local notation "Q" => U.complexPrice ht hw (Config.of (Complement.sites h a)) v

open private column_bounds from ZilberPink.Spectrum.Origin.GramVolume in
theorem unitary_channel (G : Matrix (I ⊕ J) (I ⊕ J) ℂ) (hg : G*Gᴴ = 1)
    (B : Matrix J (∀ j, E j) ℂ) (N : Matrix (I ⊕ J) (∀ j, D j) ℂ) :
    Q ((bridge κ I).plus (spread B ((G⁻¹ᵀ*N).submatrix Sum.inr id))) ≤
      Q (channel (G.submatrix Sum.inl id) B N) := by
  let T := channel (G.submatrix Sum.inl id) B N
  have hb : Operator.ComplexBound G⁻¹ᵀ 1 := by
    rw [Matrix.inv_eq_right_inv hg]
    exact (column_bounds G hg).2
  have hx : G.submatrix Sum.inl id * G⁻¹ =
      (1 : Matrix (I ⊕ J) (I ⊕ J) ℂ).submatrix Sum.inl id := by
    rw [Matrix.inv_eq_right_inv hg]
    exact congrArg (fun A => A.submatrix Sum.inl id) hg
  have ht' : Q (T.actRow (some none) (G⁻¹ᵀ : Matrix (I ⊕ J) (I ⊕ J) ℂ)) ≤ Q T := by
    simpa only [Real.one_rpow,mul_one] using
      U.complex_actRow ht hw (Config.of (Complement.sites h a)) v T (some none) (G⁻¹ᵀ : Matrix (I ⊕ J) (I ⊕ J) ℂ) zero_le_one hb
  unfold T at ht'
  rw [channel_act,transpose_transpose,hx] at ht'
  exact (U.diagonal_channel ht hw h v a B _).trans ht'

end
end ZilberPink.Spectrum.Adelic.Evaluation
