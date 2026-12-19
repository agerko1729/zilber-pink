import ZilberPink.BBTSquareQuarticInverse
import ZilberPink.BBTSquarePeriod
import ZilberPink.LegendrePair

/-!
# Surjectivity onto the shifted j-curve
-/

namespace ZilberPink.Legendre.ShiftPlane

open Coordinates AffineLine Set Function
noncomputable section

def parameter (y : ℂ) := y + 1/y

theorem values_at {y : ℂ} (hy : y ≠ 0) (h₁ : y ≠ 1) (hm : y ≠ -1) :
    t (parameter y) ≠ 0 ∧ row (parameter y) = ![jInvariant (y+1),jInvariant y] := by
  have ha : y+1 ≠ 0 := fun h => hm (eq_neg_of_add_eq_zero_left h)
  have hb : 1-y ≠ 0 := sub_ne_zero.mpr h₁.symm
  have he : t (parameter y) = (y+1)^2*(1-y)^2 / y^2 := by
    unfold t parameter
    field_simp
    ring
  have hg : t (parameter y) ≠ 0 := by
    rw [he]
    exact div_ne_zero (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)) (pow_ne_zero _ hy)
  refine ⟨hg,?_⟩
  have hq : 1-(y+1) = -y := by ring
  unfold row U V
  rw [he]
  funext i
  fin_cases i
  · change 256*(_+_) = jInvariant (y+1)
    unfold jInvariant parameter
    rw [hq]
    field_simp
    ring
  change 256*(_-_) = jInvariant y
  unfold jInvariant parameter
  field_simp
  ring

theorem exists_preimage {s : ℂ} (hs : t s ≠ 0) :
    ∃ y : ℂ, y ≠ 0 ∧ y ≠ 1 ∧ y ≠ -1 ∧ parameter y = s := by
  obtain ⟨q,hq⟩ := IsAlgClosed.exists_pow_nat_eq (s^2-4) (by decide : 0 < 2)
  let y := (s+q)/2
  have h : y^2-s*y+1 = 0 := by unfold y; linear_combination hq/4
  have hy : y ≠ 0 := by intro he; norm_num [he] at h
  refine ⟨y,hy,?_,?_,?_⟩
  · intro he
    rw [he] at h
    apply hs
    unfold t
    linear_combination -(s+2)*h
  · intro he
    rw [he] at h
    apply hs
    unfold t
    linear_combination (s-2)*h
  unfold parameter
  field_simp
  linear_combination h

abbrev values := ModularSquare.values first second

theorem values_eq (x : Space triple) : values x = ![jInvariant (coord x), jInvariant (coord x-1)] := by
  change ![jInvariant (coord x-0),jInvariant (coord x-1)] = _
  rw [sub_zero]

theorem row_eq_values (x : Space triple) :
    t (parameter (coord x - 1)) ≠ 0 ∧ row (parameter (coord x - 1)) = values x := by
  have h₀ : coord x ≠ 0 := by simpa [first,shifted] using first.nonzero x
  have hm : coord x - 1 ≠ -1 := by intro h; apply h₀; linear_combination h
  have h := values_at (y := coord x - 1) (second.nonzero x) (second.ne_one x) hm
  rw [sub_add_cancel,← values_eq] at h
  exact h

theorem j_range : range values = quartic := by
  ext p
  constructor
  · rintro ⟨x,rfl⟩
    obtain ⟨h,he⟩ := row_eq_values x
    exact he ▸ row_mem h
  intro hp
  obtain ⟨s,hs,rfl⟩ := exists_parameter hp
  obtain ⟨y,hy,h₁,hm,rfl⟩ := exists_preimage hs
  have h : y+1 ∉ triple := by
    simp only [triple,Finset.mem_insert,Finset.mem_singleton,not_or]
    refine ⟨fun h => hm (eq_neg_of_add_eq_zero_left h),?_,?_⟩
    · intro h; apply hy; linear_combination h
    intro h; apply h₁; linear_combination h
  refine ⟨of _ h,?_⟩
  rw [values_eq,coord_of,add_sub_cancel_right]
  exact (values_at hy h₁ hm).2.symm

end
end ZilberPink.Legendre.ShiftPlane
