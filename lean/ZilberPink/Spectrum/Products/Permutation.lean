import ZilberPink.Spectrum.Products.Multiple

/-!
# Permuting the rows and cloud coordinates of a presentation

Two operands of a directed gap may use different permutations of their
equations and cloud coordinates. The output relabeling must be the same.
-/

namespace ZilberPink.Spectrum.Presentation
open Matrix
noncomputable section

variable {κ I J I' J' V W : Type} {D E D' E' : κ → Type}

def Rearrange (p : V ≃ W) (A : Matrix (I ⊕ V) (∀ j, D j) ℂ)
    (B : Matrix (J ⊕ W) (∀ j, E j) ℂ) : Prop :=
  ∃ (i : I ≃ J) (d : ∀ j, D j ≃ E j), A = B.submatrix (i.sumCongr p) (Equiv.piCongrRight d)

theorem Rearrange.of_joint {A : Matrix (I ⊕ V) (∀ j, D j) ℂ}
    {B : Matrix (J ⊕ W) (∀ j, E j) ℂ} (p : V ≃ W)
    (a : I ⊕ V ≃ J ⊕ W) (d : ∀ j, D j ≃ E j)
    (ho : ∀ v, a (.inr v) = .inr (p v)) (he : A = B.submatrix a (Equiv.piCongrRight d)) :
    Rearrange p A B := by
  have h (i : I) : ∃ j, a (.inl i) = .inl j := by
    cases e : a (.inl i) with
    | inl j => exact ⟨j, rfl⟩
    | inr w =>
      have hw : a (.inl i) = a (.inr (p.symm w)) := by rw [ho, p.apply_symm_apply, e]
      cases a.injective hw
  choose f hf using h
  have hi : Function.Injective f := by
    intro i j hij
    apply Sum.inl_injective (β := V)
    apply a.injective
    rw [hf, hf, hij]
  have hs : Function.Surjective f := by
    intro j
    obtain ⟨i | v, hv⟩ := a.surjective (.inl j)
    · exact ⟨i, Sum.inl_injective ((hf i).symm.trans hv)⟩
    rw [ho] at hv
    cases hv
  let b := Equiv.ofBijective f ⟨hi, hs⟩
  have hb : a = b.sumCongr p := by
    apply Equiv.ext
    rintro (i | v)
    · exact hf i
    exact ho v
  exact ⟨b, d, hb ▸ he⟩

theorem Rearrange.refl (A : Matrix (I ⊕ V) (∀ j, D j) ℂ) : Rearrange (Equiv.refl V) A A :=
  Rearrange.of_joint _ (Equiv.refl _) (fun _ => Equiv.refl _) (fun _ => rfl) rfl

theorem Rearrange.symm {p : V ≃ W}
    {A : Matrix (I ⊕ V) (∀ j, D j) ℂ} {B : Matrix (J ⊕ W) (∀ j, E j) ℂ}
    (h : Rearrange p A B) : Rearrange p.symm B A := by
  obtain ⟨i, d, rfl⟩ := h
  refine ⟨i.symm, fun j => (d j).symm, ?_⟩
  ext r x
  change B r x = B ((i.sumCongr p) ((i.sumCongr p).symm r))
    (Equiv.piCongrRight d ((Equiv.piCongrRight d).symm x))
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem Rearrange.trans {T : Type} {p : V ≃ W} {q : W ≃ T}
    {A : Matrix (I ⊕ V) (∀ j, D j) ℂ} {B : Matrix (J ⊕ W) (∀ j, E j) ℂ}
    {C : Matrix (I' ⊕ T) (∀ j, D' j) ℂ}
    (ha : Rearrange p A B) (hb : Rearrange q B C) : Rearrange (p.trans q) A C := by
  obtain ⟨i, d, rfl⟩ := ha
  obtain ⟨j, e, rfl⟩ := hb
  refine ⟨i.trans j, fun k => (d k).trans (e k), ?_⟩
  ext (u | v) x <;> rfl

theorem Rearrange.join [Fintype κ] [DecidableEq κ]
    [∀ j, Fintype (D j)] [∀ j, Fintype (E j)] [∀ j, Fintype (D' j)] [∀ j, Fintype (E' j)]
    {p : V ≃ W} {A : Matrix (I ⊕ V) (∀ j, D j) ℂ} {B : Matrix (J ⊕ V) (∀ j, E j) ℂ}
    {A' : Matrix (I' ⊕ W) (∀ j, D' j) ℂ} {B' : Matrix (J' ⊕ W) (∀ j, E' j) ℂ}
    (ha : Rearrange p A A') (hb : Rearrange p B B') :
    Rearrange p (joinRows 1 (pair D E A B)) (joinRows 1 (pair D' E' A' B')) := by
  obtain ⟨i, d, rfl⟩ := ha
  obtain ⟨j, e, rfl⟩ := hb
  refine ⟨i.sumCongr j, fun k => (d k).sumCongr (e k), ?_⟩
  refine (join_columns (A'.submatrix (i.sumCongr p) id) (B'.submatrix (j.sumCongr p) id)
    d e).trans ?_
  ext ((u | v) | w) x <;> rfl

namespace Data
variable (P : Data) {D E D' E' : P.κ → Type} {p : V ≃ W}
    [Fintype I] [Fintype J] [Fintype I'] [Fintype J'] [Fintype V] [Fintype W]
    [∀ j, Fintype (D j)] [∀ j, Fintype (E j)] [∀ j, Fintype (D' j)] [∀ j, Fintype (E' j)]
    {A : Matrix (I ⊕ V) (∀ j, D j) ℂ} {B : Matrix (J ⊕ V) (∀ j, E j) ℂ}
    {A' : Matrix (I' ⊕ W) (∀ j, D' j) ℂ} {B' : Matrix (J' ⊕ W) (∀ j, E' j) ℂ}
local notation "vol" => P.eval.ppVolume P.positive P.nonneg P.h P.place
local notation "gap" => P.eval.ppGap P.positive P.nonneg P.h P.place

theorem rearrange_volume (ha : Rearrange p A A') : vol D A = vol D' A' := by
  obtain ⟨i, d, rfl⟩ := ha
  refine (P.eval.ppVolume_columns P.positive P.nonneg P.h P.place
    (A'.submatrix (i.sumCongr p) id) d).trans ?_
  exact congrArg₂ (· - ·) (P.rowVolume_submatrix A' (i.sumCongr p))
    (P.rowVolume_submatrix (equations A') i)

theorem rearrange_gap (ha : Rearrange p A A') (hb : Rearrange p B B') :
    gap D E A B = gap D' E' A' B' :=
  congrArg₂ (· - ·) (P.rearrange_volume (ha.join hb)) (P.rearrange_volume hb)

end Data
end
end ZilberPink.Spectrum.Presentation

/-!
## Permuting and regrouping minimal products

Use the original row pairs as common coordinates. Reordering
the factors permutes the equation slots and the letters at
each site, with the specified permutation of the outputs.
See §B5 of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation.WireCatalogue
open Matrix
noncomputable section

private theorem align {κ I J V W L : Type} {D E F : κ → Type} (p : V ≃ W)
    {A : Matrix (I ⊕ V) (∀ j, D j) ℂ} {B : Matrix (J ⊕ W) (∀ j, E j) ℂ}
    {T : Matrix L (∀ j, F j) ℂ} {g : I ⊕ V ≃ L} {d : ∀ j, D j ≃ F j}
    (ha : A = T.submatrix g (Equiv.piCongrRight d)) (h : J ⊕ W ≃ L) (e : ∀ j, E j ≃ F j)
    (ho : ∀ v, g (.inr v) = h (.inr (p v))) (hb : B = T.submatrix h (Equiv.piCongrRight e)) :
    Rearrange p A B := by
  refine Rearrange.of_joint p (g.trans h.symm) (fun j => (d j).trans (e j).symm) ?_ ?_
  · intro v
    rw [Equiv.trans_apply,ho,h.symm_apply_apply]
  rw [ha,hb]
  ext i x
  simp only [submatrix_apply,Equiv.trans_apply,Equiv.apply_symm_apply]
  congr 1
  funext j
  exact ((e j).apply_symm_apply _).symm

def exchange (V W K : Type) : V × W × K ≃ W × V × K :=
  ((Equiv.prodAssoc V W K).symm.trans ((Equiv.prodComm V W).prodCongr (Equiv.refl K))).trans
    (Equiv.prodAssoc W V K)

def cycle (V W K : Type) : V × W × K ≃ K × V × W :=
  (Equiv.prodAssoc V W K).symm.trans (Equiv.prodComm (V × W) K)

variable (P : Data) (X Y Z : WireCatalogue P.κ) {V W K : Type} [Fintype V] [Fintype W] [Fintype K]
    (A : System X.X V) (B : System Y.X W) (C : System Z.X K)
local notation "AB" => System.multiple A B Complement.Order.minimal
local notation "BC" => System.multiple B C Complement.Order.minimal
local notation "ABC" => Data.assignment (data P (X.mul (Y.mul Z))) (System.multiple A BC Complement.Order.minimal)

theorem minimal_swap :
    Rearrange (Equiv.prodComm V W) (((X.mul Y).data P).assignment AB)
      (((Y.mul X).data P).assignment (B.multiple A .minimal)) := by
  refine align _ (X.minimal_assignment P Y A B) ((B.joint A).trans (Equiv.prodComm _ _))
    (fun j => (Y.permute P X B A j).trans (Equiv.prodComm _ _)) ?_ ?_
  · rintro ⟨a,b⟩
    simp [System.joint_out]
  rw [Y.minimal_assignment]
  ext i x
  exact mul_comm _ _

private def tripleRows := (A.joint BC).trans ((Equiv.refl _).prodCongr (B.joint C))

private def tripleSites (j : P.κ) :=
  (X.permute P (Y.mul Z) A BC j).trans ((Equiv.refl _).prodCongr (Y.permute P Z B C j))

private theorem triple_out (a : V) (b : W) (c : K) :
    X.tripleRows P Y Z A B C (.inr (a,b,c)) = (.inr a,.inr b,.inr c) := by
  simp [tripleRows,System.joint_out]

private theorem triple_assignment :
    ABC = (productRows ((X.data P).assignment A)
      (productRows ((Y.data P).assignment B) ((Z.data P).assignment C))).submatrix
        (X.tripleRows P Y Z A B C) (Equiv.piCongrRight (X.tripleSites P Y Z A B C)) := by
  rw [X.minimal_assignment P (Y.mul Z),Y.minimal_assignment]
  rfl

theorem minimal_assoc :
    Rearrange (Equiv.prodAssoc V W K).symm ABC
      ((((X.mul Y).mul Z).data P).assignment ((AB).multiple C .minimal)) := by
  let i := ((AB).joint C).trans (((A.joint B).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
  let d j := ((X.mul Y).permute P Z AB C j).trans
    (((X.permute P Y A B j).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _))
  refine align _ (X.triple_assignment P Y Z A B C) i d ?_ ?_
  · rintro ⟨a,b,c⟩
    simp [i,triple_out,System.joint_out]
  rw [(X.mul Y).minimal_assignment P Z,X.minimal_assignment]
  ext r x
  exact mul_assoc _ _ _

theorem minimal_exchange :
    Rearrange (exchange V W K) ABC
      (((Y.mul (X.mul Z)).data P).assignment (B.multiple (A.multiple C .minimal) .minimal)) := by
  refine align _ (X.triple_assignment P Y Z A B C)
    ((Y.tripleRows P X Z B A C).trans (exchange _ _ _))
    (fun j => (Y.tripleSites P X Z B A C j).trans (exchange _ _ _)) ?_ ?_
  · rintro ⟨a,b,c⟩
    change _ = exchange _ _ _ (Y.tripleRows P X Z B A C (.inr (b,a,c)))
    rw [triple_out,triple_out]
    rfl
  rw [Y.triple_assignment]
  ext r x
  exact mul_left_comm _ _ _

theorem minimal_cycle :
    Rearrange (cycle V W K) ABC
      (((Z.mul (X.mul Y)).data P).assignment (C.multiple AB .minimal)) :=
  (X.minimal_assoc P Y Z A B C).trans ((X.mul Y).minimal_swap P Z AB C)

end
end ZilberPink.Spectrum.Presentation.WireCatalogue
