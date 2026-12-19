import ZilberPink.ABWIntrinsic
import ZilberPink.ACJBoxes

/-!
# The annihilator of a subgroup in adapted coordinates

Each copy of a label pairs with an element of the
subgroup by the corresponding coordinates in the
given integral frame, reduced modulo the band.
-/

namespace ZilberPink.DyadicOrbit.Readings

open Set
noncomputable section

open ShortRows
local notation "R" => ℤ_[2]
variable {q : ℕ} (F : Frame q) (J : Finset (Fin q)) (Δ : Submodule R (Space q)) (h b : ℕ)

abbrev Index := Fin b × J

abbrev modulus (_ : Index J b) := 2^h

abbrev BandLabels := Index J b → ZMod (2^h)

def annihilator : AddSubgroup (BandLabels J h b) where
  carrier := {y | ∀ k, ∀ x ∈ Δ, ∑ j : J, y (k,j) * PadicInt.toZModPow h (F.eval j x) = 0}
  zero_mem' := by intro k x hx; simp
  add_mem' ha hc := by
    intro k x hx
    simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib,ha k x hx,hc k x hx,add_zero]
  neg_mem' ha := by
    intro k x hx
    simp only [Pi.neg_apply,neg_mul,Finset.sum_neg_distrib,ha k x hx,neg_zero]

def extend (f : J → ℤ) : ZVec q := fun j => if hj : j ∈ J then f ⟨j,hj⟩ else 0

@[simp] theorem extend_apply (f : J → ℤ) (j : J) : extend J f j = f j := dif_pos j.property

theorem digit_eval (f : J → ℤ) (x : Space q) :
    PadicInt.toZModPow h (test (F.ambient (extend J f)) x) =
      ∑ j : J, (f j : ZMod (2^h)) * PadicInt.toZModPow h (F.eval j x) := by
  rw [F.ambient_eval]
  let p : Fin q → R := fun j => (extend J f j : R) * F.eval j x
  have hm : ∑ j ∈ J, p j = ∑ j, p j := Finset.sum_subset (Finset.subset_univ J) fun j _ hj => by
    simp [p,extend,hj]
  change PadicInt.toZModPow h (∑ j, p j) = _
  rw [← hm,← Finset.sum_coe_sort,map_sum]
  simp only [p,extend_apply,map_mul,map_intCast]

theorem character_of_annihilator {y : BandLabels J h b} (hy : y ∈ annihilator F J Δ h b)
    (k : Fin b) (f : J → ℤ) (hf : ∀ j, (f j : ZMod (2^h)) = y (k,j)) (hn : ∃ j, f j ≠ 0) :
    F.Character (extend J f) J Δ h := by
  obtain ⟨j,hj⟩ := hn
  refine ⟨⟨j,j.property,by rwa [extend_apply]⟩,fun x hx => ?_⟩
  have he : PadicInt.toZModPow h (test (F.ambient (extend J f)) x) = 0 := by
    simp only [digit_eval,hf]
    exact hy k x hx
  obtain ⟨c,hc⟩ := (digit_eq_zero _ _).mp he
  exact ⟨c,hc.symm⟩

theorem extend_bound {n : ℕ} {f : J → ℤ} (hf : ∀ j, (f j).natAbs ≤ n) :
    maxHeight (extend J f) ≤ n := by
  refine Finset.sup_le fun j _ => ?_
  by_cases hj : j ∈ J
  · simpa only [extend,dif_pos hj] using hf ⟨j,hj⟩
  · simp [extend,hj]

end

end ZilberPink.DyadicOrbit.Readings
