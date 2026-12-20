import ZilberPink.GaugeCorrectionFlow

/-!
# Repairing the operation in a filtered realization

A second horizontal bracket need only be linearly
isomorphic to the moving bracket at the reference
fiber. The linear isomorphism there is not required
to satisfy any filtration or loop equation.
-/

namespace ZilberPink.Fuchsian.FilteredLine

open Matrix Coordinates Filter AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {U : Data r}

def realizedOp (C : Realization V (U none)) (x : Space P) : BinOp r :=
  pullOp (bracket U (coord x)) (C.C x (coord x))

theorem FlatData.realized (h : FlatData P U) (C : Realization V (U none)) :
    V.FlatOperation (realizedOp C) := by
  apply Variation.flatOperation_of_local
  intro x
  let Q := fun z => BracketMap (C.C x z) (realizedOp C x) (bracket U z)
  have hf : ∀ᶠ z in 𝓝 (coord x), Q z := h _ (coord_notMem x) _ (C.equation_near x)
  have hk : (model P).Near x (fun y => Q (coord y)) := by
    refine ⟨0,by simp,{v | Q (v 1)},?_,fun _ _ ht => by simpa using ht⟩
    rw [chart_zero]
    have ha : Continuous (fun v : Vec 2 => v 1) := continuous_apply _
    exact (ha.continuousAt (x := ![1,coord x])).eventually hf
  apply (hk.and (C.overlap x)).mono
  rintro y ⟨he,hh⟩ hy
  let T := V.transition (V.covers y) hy
  have hp : BracketMap (C.C y (coord y)) (realizedOp C y) (bracket U (coord y)) :=
    bracketMap_pullOp _ (C.det y)
  have ht : BracketMap T.l (realizedOp C x) (realizedOp C y) := by
    have hg := (hp.inv (C.det y)).mul he
    rwa [← hh hy,nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr (C.det y))] at hg
  change BracketMap T.v _ _
  rw [← inv_eq_right_inv T.lv]
  exact ht.inv T.det_left_ne_zero

def changeBetti (C : Realization V (U none)) (L : Space P → Mat r) (hd : ∀ x, (L x).det ≠ 0)
    (ht : ∀ x y, ∀ γ : Path ((model P).point x) ((model P).point y),
      L y * (V.transportChange γ).l = (V.transportChange γ).l * L x) : Realization V (U none) where
  C x t := C.C x t * L x
  det x := by rw [det_mul]; exact mul_ne_zero (C.det x) (hd x)
  equation x := ((C.equation x).mul_const _).congr_deriv (mul_assoc ..)
  overlap x := by
    apply ((V.open_connectedPatch (smooth P) x x (V.mem_connectedPatch x)).and (C.overlap x)).mono
    rintro y ⟨hy,he⟩ h
    obtain ⟨γ,hγ⟩ := V.exists_transition_path (V.mem_connectedPatch y) hy
    have hu := ht _ _ γ
    rw [hγ] at hu
    rw [mul_assoc,hu,← mul_assoc,he h]

variable {z : Space P} (D : V.MonodromySplit (smooth P) z) {a : Fin D.s → ℤ} {A : Data D.s}

theorem presents_of_flatData (h : FlatData P A) (hr : RationalInParameter P A)
    (hl : LogarithmicEnds P (A none)) (C : Realization D.moving.variation (A none))
    (hf : ∀ x p, C.filtration x p = step a 1 p) {T : Mat D.s}
    (hd : T.det ≠ 0) (hT : BracketMap T (D.E.br ℂ) (bracket A (coord z))) : Presents D a A := by
  have hb : BracketMap (T⁻¹ * C.C z (coord z)) (realizedOp C z) (D.E.br ℂ) :=
    (hT.inv hd).mul (bracketMap_pullOp _ (C.det z))
  have hn : (T⁻¹ * C.C z (coord z)).det ≠ 0 := by
    rw [det_mul]
    exact mul_ne_zero (T.isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr hd)).ne_zero (C.det z)
  obtain ⟨L,hL,ht,hF,hb'⟩ := D.correct_global_bracket (h.realized C) hn hb
  let W := changeBetti C L hL ht
  refine ⟨hr,hl,W,fun x p => ?_,fun x u v => ?_⟩
  · rw [← hf x p]
    unfold Realization.filtration
    change (C.C x (coord x) * L x).mulVec '' _ = _
    rw [show (C.C x (coord x) * L x).mulVec = (C.C x (coord x)).mulVec ∘ (L x).mulVec from
      funext fun _ => (mulVec_mulVec ..).symm,Set.image_comp,hF]
  have hm : BracketMap (W.C x (coord x)) (D.E.br ℂ) (bracket A (coord x)) :=
    (bracketMap_pullOp _ (C.det x)).mul (hb' x)
  obtain ⟨u,rfl⟩ := W.surjective x u
  obtain ⟨v,rfl⟩ := W.surjective x v
  rw [W.bracket_frame,hm]

end
end ZilberPink.Fuchsian.FilteredLine
