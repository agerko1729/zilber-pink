import ZilberPink.SpinLiftChange
import ZilberPink.IntegralSimilitude

/-!
# Integral entries recovered from the spin representation
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

private theorem integer_root {x : ℂ} (hr : ∃ a : ℚ, (a:ℂ) = x) (hi : ∃ n : ℤ, (n:ℂ) = x^2) :
    ∃ n : ℤ, (n:ℂ) = x := by
  obtain ⟨a,rfl⟩ := hr
  obtain ⟨n,hn⟩ := hi
  have he : a^2 = (n:ℚ) := by exact_mod_cast hn.symm
  have hd : a.den^2 = 1 := by rw [←Rat.den_pow,he];simp
  have hm : a.den = 1 := by nlinarith
  exact ⟨a.num,by exact_mod_cast (Rat.den_eq_one_iff a).mp hm⟩

private theorem integer_entries {B : Mat 2} (hr : ∀ i j, ∃ a : ℚ, (a:ℂ) = B i j)
    (hi : ∀ i j, ∃ n : ℤ, (n:ℂ) = sym B i j) (i j : Fin 2) : ∃ n : ℤ, (n:ℂ) = B i j := by
  apply integer_root (hr _ _)
  fin_cases i <;> fin_cases j
  · exact hi 0 0
  · exact hi 0 2
  · exact hi 2 0
  · exact hi 2 2

theorem integral_of_square {g : RationalChange 2} (h : (squareChange g).integral) : g.integral :=
  ⟨integer_entries g.l_rat h.1,integer_entries g.v_rat h.2⟩

private theorem integer_untwist {A : Mat 3} (hd : A.det^2 = 1)
    (hi : ∀ i j, ∃ n : ℤ, (n:ℂ) = twist A i j) (i j : Fin 3) : ∃ n : ℤ, (n:ℂ) = A i j := by
  obtain ⟨n,hn⟩ := hi i j
  rcases sq_eq_one_iff.mp hd with h|h
  · exact ⟨n,by simpa [twist,h] using hn⟩
  exact ⟨-n,by rw [Int.cast_neg,hn];simp [twist,h]⟩

theorem integral_of_twist {g : RationalChange 3} (hd : g.l.det^2 = 1) (hi : (twistChange g).integral) :
    g.integral := by
  have he : g.v.det^2 = 1 := by rw [←one_mul (g.v.det^2),←hd,←mul_pow,←det_mul,g.lv,det_one,one_pow,hd]
  exact ⟨integer_untwist hd hi.1,integer_untwist he hi.2⟩

end
end ZilberPink.Fuchsian.SpinSquare
