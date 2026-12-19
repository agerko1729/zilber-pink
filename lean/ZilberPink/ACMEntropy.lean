import ZilberPink.ACJEntropy

/-!
# Entropy of exact and constant readings

For uniform labels the loss of entropy is zero for
an exact reading and maximal for a constant one.
-/

namespace ZilberPink.DyadicOrbit.Readings

open Set
noncomputable section

variable {X Y : Type} [DecidableEq Y] {U : Finset X} {r : X → Y}

theorem entropy_eq_log (hu : U.Nonempty) (he : InjOn r U) : entropy U r = Real.log U.card := by
  classical
  have hn : (U.card:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hu.card_pos.ne'
  have hv {x : X} (hx : x ∈ U) : probability U r (r x) = (U.card:ℝ)⁻¹ := by
    have hi : U.filter (fun z => r z = r x) = {x} := by
      ext z
      simp only [Finset.mem_filter,Finset.mem_singleton]
      exact ⟨fun h => he h.1 hx h.2,fun h => h.symm ▸ ⟨hx,rfl⟩⟩
    simp [probability,hi]
  rw [entropy,Finset.sum_image he]
  calc
    _ = ∑ _x ∈ U, Real.negMulLog ((U.card:ℝ)⁻¹) := Finset.sum_congr rfl fun x hx => by rw [hv hx]
    _ = Real.log U.card := by
      rw [Finset.sum_const,nsmul_eq_mul,Real.negMulLog,Real.log_inv,neg_mul_neg,← mul_assoc,mul_inv_cancel₀ hn,one_mul]

theorem entropy_const (hu : U.Nonempty) (y : Y) : entropy U (fun _ => y) = 0 := by
  refine le_antisymm ?_ (entropy_nonneg _ _ hu)
  have hh : (U.image fun _ => y).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    simp
  simpa using entropy_bound U (fun _ => y) hu hh

def loss [Fintype X] (r : X → Y) : ℝ := Real.log (Fintype.card X) - entropy Finset.univ r

theorem loss_nonneg [Fintype X] [Nonempty X] (r : X → Y) : 0 ≤ loss r :=
  sub_nonneg.mpr (entropy_bound _ _ Finset.univ_nonempty (Finset.card_image_le.trans_eq Finset.card_univ))

theorem loss_of_injective [Fintype X] [Nonempty X] {r : X → Y} (h : Function.Injective r) : loss r = 0 := by
  rw [loss,entropy_eq_log Finset.univ_nonempty h.injOn,Finset.card_univ,sub_self]

theorem loss_const [Fintype X] [Nonempty X] (y : Y) : loss (fun _ : X => y) = Real.log (Fintype.card X) := by
  rw [loss,entropy_const Finset.univ_nonempty,sub_zero]

end

end ZilberPink.DyadicOrbit.Readings
