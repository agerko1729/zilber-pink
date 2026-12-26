import Mathlib.Analysis.Matrix.Spectrum
import ZilberPink.Spectrum.Presentations.Coordinates
import ZilberPink.Spectrum.Presentations.Flags
import ZilberPink.Spectrum.Presentations.Metric

/-!
# Coordinates adapted to the image of a row action minus the identity

Diagonalizing the Gram matrix of the difference puts its image
in the last coordinates. Conjugation therefore leaves all the
first coordinate readings unchanged. See §B3 of OpenAI, *Adelic
comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Origin
open Matrix Unitary
open scoped ComplexOrder
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V] (g : Matrix V V ℂ)

abbrev Split := Fin (Fintype.card V - (g-1).rank) ⊕ Fin (g-1).rank

/-- The basis is unitary, so the origin still has Gram matrix one. -/
theorem exists_unitary_split :
    ∃ (e : Split g ≃ V) (A : Matrix V V ℂ), A.det ≠ 0 ∧ A*Aᴴ = 1 ∧
      ∀ i j, ((A*g*A⁻¹).submatrix e e) (Sum.inl i) j =
        (1 : Matrix (Split g) (Split g) ℂ) (Sum.inl i) j := by
  let B := g-1
  let H := isHermitian_mul_conjTranspose_self B
  let U := star H.eigenvectorUnitary
  let A : Matrix V V ℂ := U
  have ha : A.det ≠ 0 := ((isUnit_iff_isUnit_det A).mp isUnit_coe).ne_zero
  have hd : (A*B)*(A*B)ᴴ = diagonal (fun i => (H.eigenvalues i:ℂ)) := by
    rw [conjTranspose_mul, ← mul_assoc, mul_assoc A B Bᴴ]
    exact H.conjStarAlgAut_star_eigenvectorUnitary
  let p := fun i => H.eigenvalues i = 0
  let f := Equiv.sumCompl p
  have hr : Fintype.card {i // ¬ p i} = B.rank :=
    H.rank_eq_card_non_zero_eigs.symm.trans (rank_self_mul_conjTranspose B)
  have hl : Fintype.card {i // p i} = Fintype.card V - B.rank := by
    rw [← Fintype.card_congr f,Fintype.card_sum,hr,Nat.add_sub_cancel_right]
  let l := (Fintype.equivFinOfCardEq hl).symm
  let r := (Fintype.equivFinOfCardEq hr).symm
  let e : Split g ≃ V := (l.sumCongr r).trans f
  refine ⟨e,A,ha,coe_mul_star_self U,fun i j => ?_⟩
  let k := e (.inl i)
  have hk : H.eigenvalues k = 0 := (l i).property
  have hz : (A*B) k = 0 := by
    apply dotProduct_self_star_eq_zero.mp
    change ((A*B)*(A*B)ᴴ) k k = 0
    rw [hd,diagonal_apply_eq,hk,Complex.ofReal_zero]
  have he : A*g*A⁻¹ = (A*B)*A⁻¹ + 1 := by
    simp [B,mul_sub,sub_mul,mul_nonsing_inv A (isUnit_iff_ne_zero.mpr ha)]
  have hc : ((A*B)*A⁻¹) k (e j) = 0 := by
    rw [Matrix.mul_apply,hz]
    simp
  change (A*g*A⁻¹) k (e j) = _
  rw [he,Matrix.add_apply,hc,zero_add]
  simp [k,one_apply]

end
end ZilberPink.Spectrum.Origin

/-!
## Changes of coordinates invisible after projection

If the discarded block has negligible dimension at the reference
scale, projection is injective between any two fixed shifts of an
anchor. Thus an invertible row action fixing the anchor and the
projected coordinates fixes the entire bounded component. See §B3
of OpenAI, *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation
open Filter Matrix
open scoped Topology
noncomputable section

namespace System
variable {γ : Type} [Fintype γ] {X : γ → Type} [∀ t, Fintype (X t)]
    {V Z : Type} [Fintype V] [Fintype Z] (A B : System X (V ⊕ Z))

theorem first_join : (A.join B).first = A.first.join B.first := by
  unfold join first
  congr 1
  ext ((i|j)|v) ⟨⟨t,k|k⟩,x⟩ <;> rfl

theorem first_scale (a : ℝ) : (A.scale a).first = A.first.scale a := by
  classical
  unfold scale first
  congr 1
  ext (i|v) x <;> simp [flagFirst,flagLast,equations,Matrix.mul_apply,Fintype.sum_sum_type,
    Matrix.one_apply,ite_mul,mul_ite]

variable [DecidableEq (V ⊕ Z)] (g : Matrix (V ⊕ Z) (V ⊕ Z) ℂ) (hg : g.det ≠ 0)
    (hπ : ∀ y j, g.mulVec y (.inl j) = y (.inl j))

include hπ in
theorem first_change : (A.change g hg).first = A.first := by
  classical
  unfold change first
  congr 1
  ext (i|v) x
  · simp [flagFirst,flagLast,equations,Matrix.mul_apply,Fintype.sum_sum_type,Matrix.one_apply,ite_mul]
  change (fromBlocks (1 : Matrix A.I A.I ℂ) 0 0 g * A.rows) (.inr (.inl v)) x =
    A.rows (.inr (.inl v)) x
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  simp only [fromBlocks_apply₂₁,fromBlocks_apply₂₂,Matrix.zero_apply,zero_mul,Finset.sum_const_zero,zero_add]
  exact hπ (fun j => A.rows (.inr j) x) v

include hπ in
/-- The maps insert zero and add the two copies of each variable. -/
theorem first_join_change :
    A.first.Literal (A.join (A.change g hg)).first 1 ∧
      (A.join (A.change g hg)).first.Literal A.first 1 := by
  rw [first_join,first_change _ g hg hπ]
  exact ⟨Literal.left_join _ _,(Literal.refl _).join_le (Literal.refl _)⟩

end System

namespace Scales
variable {α : Type*} {l : Filter α} (M : Scales l) (V Z : α → Type)
    [∀ i, Fintype (V i)] [∀ i, Fintype (Z i)]
local notation "W" => fun i => V i ⊕ Z i
local notation "C" => M.calculus W
local notation "S" => M.action W

theorem first_sup (x y : (C).Space) :
    M.first V Z (x ⊔ y) = M.first V Z x ⊔ M.first V Z y := by
  obtain ⟨A,rfl⟩ := (C).point_surjective x
  obtain ⟨B,rfl⟩ := (C).point_surjective y
  change (M.calculus V).point (A.join B).first = (M.calculus V).point (A.first.join B.first)
  exact congrArg _ (Family.ext _ _ (funext fun i => (A.sys i).first_join (B.sys i)))

theorem first_iso (a : ℝ) (x : (C).Space) :
    M.first V Z ((S).iso a x) = (M.action V).iso a (M.first V Z x) := by
  obtain ⟨A,rfl⟩ := (C).point_surjective x
  change (M.calculus V).point (A.shift a).first = (M.calculus V).point (A.first.shift a)
  exact congrArg _ (Family.ext _ _ (funext fun i => (A.sys i).first_scale _))

theorem last_iso_value (a : ℝ) (x : (C).Space) :
    (M.calculus Z).value (M.last V Z ((S).iso a x)) =
      (M.calculus Z).value (M.last V Z x) + M.increment Z a := by
  have he : M.increment W a = M.increment V a + M.increment Z a := by
    unfold increment
    rw [← map_add]
    apply congrArg
    funext i
    simp only [Pi.add_apply,Fintype.card_sum,Nat.cast_add,add_mul,add_div]
  have h := (S).iso_unit a x
  rw [M.value_flag V Z,M.value_flag V Z x,first_iso,(M.action V).iso_unit,he,add_add_add_comm] at h
  exact add_left_cancel h

variable (hz : Tendsto (fun i => (Fintype.card (Z i) : ℝ) / M.s i) l (𝓝 0))

include hz in
/-- On each bounded interval about O the conditional volume is constant. -/
theorem last_bounded_value {a b : ℝ} {O x : (C).Space}
    (ha : (S).iso a O ≤ x) (hb : x ≤ (S).iso b O) :
    (M.calculus Z).value (M.last V Z x) = (M.calculus Z).value (M.last V Z O) := by
  have hs (r : ℝ) : M.increment Z r = 0 := by
    rw [increment,← map_zero (Asymptotic.const l),Asymptotic.mk_eq_const]
    simpa only [div_mul_eq_mul_div,zero_mul] using hz.mul_const r
  have h := (M.calculus Z).value_mono.comp (M.last V Z).monotone
  have hl := h ha
  have hu := h hb
  simp only [Function.comp_apply,last_iso_value,hs,add_zero] at hl hu
  exact le_antisymm hu hl

include hz in
theorem eq_of_first_eq {a b : ℝ} {O x y : (C).Space}
    (hx : (S).iso a O ≤ x) (hx' : x ≤ (S).iso b O)
    (hy : (S).iso a O ≤ y) (hy' : y ≤ (S).iso b O)
    (he : M.first V Z x = M.first V Z y) : x = y := by
  have hxv := M.last_bounded_value V Z hz hx hx'
  have hyv := M.last_bounded_value V Z hz hy hy'
  have hsv := M.last_bounded_value V Z hz (hx.trans le_sup_left) (sup_le hx' hy')
  have hxi : x = x ⊔ y := (C).eq_of_value_eq le_sup_left (by
    rw [M.value_flag V Z x,M.value_flag V Z (x ⊔ y),first_sup,hxv,hsv,he,sup_idem])
  have hyi : y = x ⊔ y := (C).eq_of_value_eq le_sup_right (by
    rw [M.value_flag V Z y,M.value_flag V Z (x ⊔ y),first_sup,hyv,hsv,he,sup_idem])
  exact hxi.trans hyi.symm

variable [∀ i, DecidableEq (V i ⊕ Z i)]
    (g : ∀ i, Matrix (V i ⊕ Z i) (V i ⊕ Z i) ℂ) (hg : ∀ i, (g i).det ≠ 0)
    (hπ : ∀ i y j, (g i).mulVec y (.inl j) = y (.inl j))
local notation "F" => Family.changeMap (M:=M) g hg

include hπ in
theorem first_change (x : (C).Space) : M.first V Z ((F) x) = M.first V Z x := by
  obtain ⟨A,rfl⟩ := (C).point_surjective x
  change (M.calculus V).point (A.change g hg).first = (M.calculus V).point A.first
  exact congrArg _ (Family.ext _ _ (funext fun i => (A.sys i).first_change (g i) (hg i) (hπ i)))

include hz hπ in
theorem change_kernel {O x : (C).Space} (ho : (F) O = O) {a b : ℝ}
    (ha : (S).iso a O ≤ x) (hb : x ≤ (S).iso b O) : (F) x = x := by
  have he (r : ℝ) : (F) ((S).iso r O) = (S).iso r O := by
    trans (S).iso r ((F) O)
    · obtain ⟨A,rfl⟩ := (C).point_surjective O
      exact congrArg (C).point (A.change_shift g hg r).symm
    rw [ho]
  have hl := (F).monotone ha
  have hu := (F).monotone hb
  rw [he] at hl hu
  exact M.eq_of_first_eq V Z hz hl hu ha hb (M.first_change V Z g hg hπ x)

variable {L : Ultrafilter α} (P : Scales (L : Filter α))
    {R : ℝ} (hR : 0 < R) (hs : ∀ i, P.s i = Fintype.card (V i ⊕ Z i) * R)

include hπ in
theorem change_bounded (hZ : Tendsto (fun i => (Fintype.card (Z i) : ℝ) / P.s i)
    (L : Filter α) (𝓝 0)) {O : (P.calculus W).Space}
    (ho : Family.changeMap g hg O = O) (x : (P.shifted W hR hs).Bounded O) :
    Family.changeMap g hg x.val = x.val := by
  obtain ⟨a,b,ha,hb⟩ := x.property
  exact P.change_kernel V Z hZ g hg hπ ho ha hb

end Scales

end
end ZilberPink.Spectrum.Presentation

/-!
## Passing from a split kernel to a perturbation of negligible rank

Change coordinates on the whole interval between two shifts of a
fixed point. In the new basis the action preserves the first output
and the remaining coordinates have negligible relative dimension.
See §B3 of OpenAI, *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation
open Matrix Filter
open scoped Topology
noncomputable section

namespace System
variable {γ V Z : Type} [Fintype γ] [Fintype V] [DecidableEq V] [Fintype Z] [DecidableEq Z]
    {X : γ → Type} [∀ t, Fintype (X t)] (T : System X V)

theorem conjugate (e : Z ≃ V) (g A : Matrix V V ℂ) (hg : g.det ≠ 0) (hA : A.det ≠ 0)
    (hG : ((A*g*A⁻¹).submatrix e e).det ≠ 0) :
    ((T.change g hg).change A hA).relabel e =
      ((T.change A hA).relabel e).change ((A*g*A⁻¹).submatrix e e) hG := by
  classical
  let f := (Equiv.refl T.I).sumCongr e
  let H (m : Matrix V V ℂ) := fromBlocks (1 : Matrix T.I T.I ℂ) 0 0 m
  let G := A*g*A⁻¹
  have he : fromBlocks (1 : Matrix T.I T.I ℂ) 0 0 (G.submatrix e e) = (H G).submatrix f f := by
    ext (i|i) (j|j) <;> rfl
  have hm : G*A = A*g := by
    rw [show G = A*g*A⁻¹ from rfl,Matrix.mul_assoc,nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA),mul_one]
  have hh : H A * H g = H G * H A := by simp [H,fromBlocks_multiply,hm]
  unfold relabel change
  congr 1
  change (H A * (H g * T.rows)).submatrix f id =
    fromBlocks (1 : Matrix T.I T.I ℂ) 0 0 (G.submatrix e e) * (H A * T.rows).submatrix f id
  rw [he,submatrix_mul_equiv,← Matrix.mul_assoc,hh,Matrix.mul_assoc]

end System

namespace Family
variable {α : Type*} {l : Filter α} {M : Scales l} {V Z : α → Type}
    [∀ i, Fintype (V i)] [∀ i, Fintype (Z i)] (e : ∀ i, Z i ≃ V i)
local notation "C" => M.calculus V

theorem relabelMap_injective : Function.Injective (relabelMap (M:=M) e) := by
  have h : Function.LeftInverse (relabelMap (M:=M) (fun i => (e i).symm)) (relabelMap e) := by
    intro x
    obtain ⟨T,rfl⟩ := (C).point_surjective x
    simp only [relabelMap_point,relabel_symm]
  exact h.injective

theorem relabelMap_shift (a : ℝ) (x : (C).Space) :
    relabelMap e ((M.action V).iso a x) = (M.action Z).iso a (relabelMap e x) := by
  obtain ⟨T,rfl⟩ := (C).point_surjective x
  exact congrArg (M.calculus Z).point (T.relabel_shift e a).symm

variable [∀ i, DecidableEq (V i)] (g : ∀ i, Matrix (V i) (V i) ℂ) (hg : ∀ i, (g i).det ≠ 0)

theorem changeMap_injective : Function.Injective (changeMap (M:=M) g hg) := by
  have hi i : (g i)⁻¹.det ≠ 0 := by simp [det_nonsing_inv,hg]
  have h : Function.LeftInverse (changeMap (M:=M) (fun i => (g i)⁻¹) hi) (changeMap g hg) := by
    intro x
    obtain ⟨T,rfl⟩ := (C).point_surjective x
    simp only [changeMap_point,change_inv]
  exact h.injective

theorem changeMap_shift (a : ℝ) (x : (C).Space) :
    changeMap g hg ((M.action V).iso a x) = (M.action V).iso a (changeMap g hg x) := by
  obtain ⟨T,rfl⟩ := (C).point_surjective x
  exact congrArg (C).point (T.change_shift g hg a).symm

variable [∀ i, DecidableEq (Z i)] (A : ∀ i, Matrix (V i) (V i) ℂ) (hA : ∀ i, (A i).det ≠ 0)
local notation "G" => fun i => Matrix.submatrix (A i * g i * (A i)⁻¹) (e i) (e i)

theorem changeMap_conjugate (hG : ∀ i, ((G) i).det ≠ 0) (x : (C).Space) :
    relabelMap e (changeMap A hA (changeMap g hg x)) =
      changeMap G hG (relabelMap e (changeMap A hA x)) := by
  obtain ⟨T,rfl⟩ := (C).point_surjective x
  simp only [relabelMap_point,changeMap_point]
  exact congrArg _ (Family.ext _ _ (funext fun i =>
    (T.sys i).conjugate (e i) (g i) (A i) (hg i) (hA i) (hG i)))

end Family

namespace Scales
variable {α : Type*} {l : Filter α} (M : Scales l) (V : α → Type)
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
    (g : ∀ i, Matrix (V i) (V i) ℂ) (hg : ∀ i, (g i).det ≠ 0)

/-- A fixed point controls the entire interval between any two of
its shifts. The normalization here is the common dimension scale. -/
theorem change_sparse (hr : Tendsto (fun i => (g i-1).rank / M.s i) l (𝓝 0))
    {O x : (M.calculus V).Space} (ho : Family.changeMap g hg O = O) {a b : ℝ}
    (ha : (M.action V).iso a O ≤ x) (hb : x ≤ (M.action V).iso b O) :
    Family.changeMap g hg x = x := by
  choose e A hA _ hπ using fun i => Origin.exists_unitary_split (g i)
  let Y i := Fin (Fintype.card (V i) - (g i-1).rank)
  let Z i := Fin (g i-1).rank
  let W i := Y i ⊕ Z i
  let G i := (A i * g i * (A i)⁻¹).submatrix (e i) (e i)
  have hG i : (G i).det ≠ 0 := by
    simp [G,det_submatrix_equiv_self,det_mul,det_nonsing_inv,hg,hA]
  have hz : Tendsto (fun i => (Fintype.card (Z i) : ℝ) / M.s i) l (𝓝 0) := by
    simpa only [Z,Fintype.card_fin] using hr
  have hp i y j : (G i).mulVec y (.inl j) = y (.inl j) := by
    have he : G i (.inl j) = (1 : Matrix (W i) (W i) ℂ) (.inl j) := funext (hπ i j)
    change G i (.inl j) ⬝ᵥ y = _
    rw [he]
    exact congrFun (one_mulVec y) _
  let f : (M.calculus V).Space →o (M.calculus W).Space :=
    (Family.relabelMap e).comp (Family.changeMap A hA)
  have hf : Function.Injective f := (Family.relabelMap_injective e).comp (Family.changeMap_injective A hA)
  have he y : f (Family.changeMap g hg y) = Family.changeMap G hG (f y) :=
    Family.changeMap_conjugate e g hg A hA hG y
  have hs r : f ((M.action V).iso r O) = (M.action W).iso r (f O) := by
    change Family.relabelMap e (Family.changeMap A hA ((M.action V).iso r O)) = _
    rw [Family.changeMap_shift,Family.relabelMap_shift]
    rfl
  apply hf
  rw [he]
  exact M.change_kernel Y Z hz G hG hp ((he O).symm.trans (congrArg f ho))
    ((hs a).ge.trans (f.monotone ha)) ((f.monotone hb).trans (hs b).le)

end Scales
end
end ZilberPink.Spectrum.Presentation
