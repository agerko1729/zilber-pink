import ZilberPink.TransvectionBlock
import ZilberPink.TransvectionIndependent

/-!
# Recovering a trace-zero axis from one square-zero increment
-/

namespace ZilberPink.Coordinates.Transvection

open Module HodgeSum
open scoped ComplexOrder
noncomputable section

variable {r : ℕ}

def place (r : ℕ) (b : Bool) : Mat r →ₗ[ℂ] Mat (r+r) :=
  (blocks r r).comp (if b then LinearMap.inl ℂ _ _ else LinearMap.inr ℂ _ _)

@[simp] theorem place_left (A : Mat r) : place r true A = block A 0 := rfl
@[simp] theorem place_right (A : Mat r) : place r false A = block 0 A := rfl

theorem place_mul (b : Bool) (A B : Mat r) : place r b (A*B) = place r b A * place r b B := by
  cases b <;> simp [block_mul]

theorem place_add (A B : Mat r) : place r true A + place r false B = block A B := by
  change blocks r r (A,0) + blocks r r (0,B) = blocks r r (A,B)
  rw [← map_add]
  simp

theorem place_adjoint (b : Bool) (A B N : Mat r) (hA : A.det ≠ 0) (hB : B.det ≠ 0) :
    (block A B)⁻¹ * (place r b N).conjTranspose * block A B =
      place r b ((if b then A else B)⁻¹ * N.conjTranspose * (if b then A else B)) := by
  rw [block_inv hA hB]
  cases b <;> simp [star_blocks,block_mul]

theorem axis_full {L : Submodule ℂ (Mat (2+2))} (hl : L ≤ traceBlocks 2 2)
    (hc : ∀ X ∈ L, ∀ Y ∈ L, X*Y-Y*X ∈ L)
    {A B : Mat 2} (hA : A.PosDef) (hB : B.PosDef)
    (had : ∀ X ∈ L, ∃ T ∈ L, X.conjTranspose * block A B = block A B * T)
    (b : Bool) {N : Mat 2} (hn : N ≠ 0) (hN : N^2 = 0) (ht : place 2 b N ∈ L) :
    L.comap (place 2 b) = traceless 2 := by
  let D := L.comap (place 2 b)
  have hD : D ≤ traceless 2 := by
    intro X h
    have he := hl (show place 2 b X ∈ L from h)
    cases b
    · exact (mem_traceBlocks.mp he).2
    · exact (mem_traceBlocks.mp he).1
  let H := if b then A else B
  let Y := H⁻¹ * N.conjTranspose * H
  have hh : H.PosDef := by cases b <;> assumption
  have hu := (Matrix.isUnit_iff_isUnit_det _).mp hh.isUnit
  have hv := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  have hw := (Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit
  have hU : IsUnit (block A B).det := by rw [block_det]; exact hv.mul hw
  have hY : Y ∈ D := by
    obtain ⟨T,hT,h⟩ := had _ ht
    change place 2 b Y ∈ L
    rw [show place 2 b Y = _ from (place_adjoint b A B N hv.ne_zero hw.ne_zero).symm,
      mul_assoc,h,Matrix.nonsing_inv_mul_cancel_left _ _ hU]
    exact hT
  have hrel : N.conjTranspose * H = H * Y := by
    unfold Y
    rw [mul_assoc,Matrix.mul_nonsing_inv_cancel_left _ _ hu]
  have hC : N*Y-Y*N ∈ D := by
    change place 2 b (N*Y-Y*N) ∈ L
    rw [map_sub,place_mul b N Y,place_mul b Y N]
    exact hc _ ht _ hY
  apply Submodule.eq_of_le_of_finrank_le hD
  rw [finrank_two]
  exact three_le (L := D) ht hY hC hn hN (sandwich_ne_zero hh hrel hn)

end
end ZilberPink.Coordinates.Transvection
