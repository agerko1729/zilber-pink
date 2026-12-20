import ZilberPink.ModularDescentTate
import ZilberPink.DomainGerms

/-!
# Changing the orientation, column order and weight of polarized frames
-/

namespace ZilberPink.Coordinates
open Set Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w w' : ℤ} {a a' : Fin r → ℤ} {Q Q' : Matrix (Fin r) (Fin r) ℚ}

structure ShiftedChange (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (w' : ℤ) (a' : Fin r → ℤ) (Q' : Matrix (Fin r) (Fin r) ℚ) where
  e : RationalChange r
  σ : Equiv.Perm (Fin r)
  n : ℤ
  c : ℝ
  pos : 0 < c
  weight : w - 2*n = w'
  labels : TateShift.label a n ∘ σ = a'
  form : ∀ u v, pairing Q u v = (c : ℂ) * pairing Q' (e.l.mulVec u) (e.l.mulVec v)
  source : ∃ H, Polarized w a Q H
  target : ∃ H, Polarized w' a' Q' H

namespace ShiftedChange
variable (S : ShiftedChange w a Q w' a' Q')

def reverse : ShiftedChange w' a' Q' w a Q where
  e := S.e⁻¹
  σ := S.σ.symm
  n := -S.n
  c := S.c⁻¹
  pos := inv_pos.mpr S.pos
  weight := by have := S.weight; omega
  labels := by
    funext i
    have h := congrFun S.labels (S.σ.symm i)
    simp only [Function.comp_apply,TateShift.label,Equiv.apply_symm_apply] at h ⊢
    omega
  form := by
    intro u v
    change _ = _ * pairing Q (S.e.v.mulVec u) (S.e.v.mulVec v)
    rw [S.form,Complex.ofReal_inv,← mul_assoc,inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr S.pos.ne'),one_mul]
    simp only [Matrix.mulVec_mulVec,S.e.lv,Matrix.one_mulVec]
  source := S.target
  target := S.source

def move : Mat r →L[ℂ] Mat r := LinearMap.toContinuousLinearMap
  { toFun := fun B => ColumnOrder.reorder S.σ (S.e.l * B)
    map_add' := by intro B C; rw [mul_add]; rfl
    map_smul' := by intro t B; rw [mul_smul_comm]; rfl }

theorem move_apply (B : Mat r) : S.move B = ColumnOrder.reorder S.σ (S.e.l * B) := rfl

@[simp] theorem reverse_move (B : Mat r) : S.reverse.move (S.move B) = B := by
  ext i j
  change (S.e.v * (S.e.l * B)) i (S.σ (S.σ.symm j)) = B i j
  rw [Equiv.apply_symm_apply,← mul_assoc,S.e.vl,one_mul]

@[simp] theorem move_reverse (B : Mat r) : S.move (S.reverse.move B) = B :=
  S.reverse.reverse_move B

theorem steps (B : Mat r) (p : ℤ) : step a' (S.move B) p = S.e.l.mulVec '' step a B (p + S.n) := by
  rw [S.move_apply,ColumnOrder.steps _ _ S.labels,TateShift.steps]
  exact columnSpace_mul ..

theorem steps_eq {B C : Mat r} (he : ∀ p, step a B p = step a C p) (p : ℤ) :
    step a' (S.move B) p = step a' (S.move C) p := by
  rw [S.steps,S.steps,he]

theorem steps_iff {B C : Mat r} :
    (∀ p, step a' (S.move B) p = step a' (S.move C) p) ↔ ∀ p, step a B p = step a C p := by
  refine ⟨fun h p => ?_, S.steps_eq⟩
  simpa only [reverse_move] using S.reverse.steps_eq h p

theorem polarized {B : Mat r} (hB : Polarized w a Q B) :
    Polarized w' a' Q' (S.move B) := by
  have h : Polarized w' a' (S.e.pushPairing Q) (S.move B) := by
    have hh := TateShift.polarized S.n (S.e.polarized_pushPairing hB)
    rw [S.weight] at hh
    exact ColumnOrder.polarized _ _ S.labels hh
  have he (u v : Vec r) : pairing (S.e.pushPairing Q) u v = (S.c : ℂ) * pairing Q' u v := by
    rw [RationalChange.pairing_pushPairing,S.form]
    simp only [Matrix.mulVec_mulVec,S.e.lv,Matrix.one_mulVec]
  obtain ⟨_,ht⟩ := S.target
  refine ⟨h.basis,ht.nondegenerate,ht.parity,h.realForm,?_,?_⟩
  · intro p q u v hu hv hn
    have hh := h.orthogonal _ _ _ _ hu hv hn
    rw [he] at hh
    exact (mul_eq_zero.mp hh).resolve_left (Complex.ofReal_ne_zero.mpr S.pos.ne')
  intro p u hu hn
  have hh := h.positive _ _ hu hn
  rw [he,mul_left_comm,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at hh
  exact pos_of_mul_pos_right hh S.pos.le

theorem maps {B : Mat r} (h : B ∈ polarizedFrames w a Q) : S.move B ∈ polarizedFrames w' a' Q' := by
  obtain ⟨h,C,hC,he⟩ := h
  refine ⟨?_,S.move C,S.polarized hC,S.steps_eq he⟩
  rw [S.move_apply]
  apply ColumnOrder.det_ne_zero
  rw [Matrix.det_mul]
  exact mul_ne_zero S.e.det_left_ne_zero h

def frames : polarizedFrames w a Q ≃ₜ polarizedFrames w' a' Q' where
  toFun B := ⟨S.move B.val,S.maps B.property⟩
  invFun B := ⟨S.reverse.move B.val,S.reverse.maps B.property⟩
  left_inv B := Subtype.ext (S.reverse_move B.val)
  right_inv B := Subtype.ext (S.move_reverse B.val)
  continuous_toFun := (S.move.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (S.reverse.move.continuous.comp continuous_subtype_val).subtype_mk _

end ShiftedChange
end
end ZilberPink.Coordinates
