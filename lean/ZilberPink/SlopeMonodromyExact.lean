import ZilberPink.SlopeMonodromyDimension
import ZilberPink.SlopeMonodromyOne

/-!
# Exact maximal joint orbit dimensions on every irreducible input

One sample, even at a singular point of the input, suffices
to reach the minimal width on the input.
-/

namespace ZilberPink.Coordinates.JointGrowth

open Set WeightedVariation
noncomputable section
variable {B : ModelObj} {w : ℤ} (W : WeightedVariation B.M w) {Y : Subvariety B.X}

theorem size_cons_le {x : B.X} (hx : x ∈ (Y : Set B.X)) (L : List B.X) (hL : ∀ y ∈ L, y ∈ (Y : Set B.X)) :
    size W (x::L) ≤ W.V.data.a Y + (L.length:ℤ) * slope W Y := by
  have hv : size W (x::L) ≤ size W (L ++ [x]) :=
    size_mono W (by simp only [List.mem_cons,List.mem_append]; tauto)
  have ht := size_append_le W Y L [x] hL
  rw [width_one W Y hx,size_one] at ht
  have hq := (W.V.domain_isGreatest Y).2 ⟨x,hx,rfl⟩
  omega

theorem maximum_exact (Y : Subvariety B.X) (n : ℕ) :
    maximum W Y (n+1) = W.V.data.a Y + (n:ℤ) * slope W Y := by
  apply le_antisymm
  · obtain ⟨L,hl,hL,he⟩ := (maximum_spec W Y Y.isIrreducible.1 (n+1)).1
    cases L with
    | nil => simp at hl
    | cons x L =>
      have ht := size_cons_le W (hL x List.mem_cons_self) L (fun y hy => hL y (List.mem_cons_of_mem _ hy))
      have hk : L.length = n := Nat.succ.inj hl
      rw [hk,he] at ht
      exact ht
  induction n with
  | zero =>
    obtain ⟨x,hx,h₀⟩ := (W.V.domain_isGreatest Y).1
    rw [Nat.cast_zero,zero_mul,add_zero]
    exact (maximum_spec W Y Y.isIrreducible.1 1).2 ⟨[x],rfl,by simpa only [List.mem_singleton,forall_eq] using hx,(size_one W x).trans h₀⟩
  | succ n ih =>
    rw [Nat.cast_add,Nat.cast_one,add_mul,one_mul,← add_assoc]
    exact (add_le_add_left ih _).trans (maximum_gain W Y Y.isIrreducible.1 _)

end
end ZilberPink.Coordinates.JointGrowth
