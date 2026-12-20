import ZilberPink.ModularDescentTate
import ZilberPink.SpinLiftForm

/-!
# The indices of a moving ternary variation
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

structure Shape (a : Fin 3 → ℤ) : Prop where
  lo : ∀ i, -1 ≤ a i
  hi : ∀ i, a i ≤ 1
  top : ∃ i, a i = 1

variable {a : Fin 3 → ℤ} {Q : Square 3 ℚ} {B : Mat 3}

private theorem label_sum {w : ℤ} (h : Polarized w a Q B) :
    2*(a 0+a 1+a 2) = 3*w := by
  obtain ⟨τ,hτ⟩ := JointCusp.StepFrame.complementary a h
  have he := Equiv.sum_comp τ a
  simp only [hτ,Fin.sum_univ_three] at he
  omega

private theorem three_indices {i j k : Fin 3} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (l : Fin 3) :
    l = i ∨ l = j ∨ l = k := by omega

theorem shape_of_adjacent (h : Polarized 0 a Q B) (ha : ∃ i j, a i = a j + 1) : Shape a := by
  obtain ⟨i,j,he⟩ := ha
  obtain ⟨u,hu⟩ : ∃ u, a u = 0 := by
    have hs := label_sum h
    obtain ⟨k,hk⟩ := h.exists_complement 0
    fin_cases k
    · exact ⟨0,by change a 0 + a 0 = 0 at hk;omega⟩
    · exact ⟨2,by change a 0 + a 1 = 0 at hk;omega⟩
    exact ⟨1,by change a 0 + a 2 = 0 at hk;omega⟩
  obtain ⟨v,hv⟩ : ∃ v, 0 < a v := by
    by_cases hh : 0 < a i
    · exact ⟨i,hh⟩
    obtain ⟨k,hk⟩ := h.exists_complement j
    exact ⟨k,by omega⟩
  obtain ⟨w,hw⟩ := h.exists_complement v
  have hh (k) : a k = 0 ∨ a k = a v ∨ a k = -a v := by
    rcases three_indices (i:=u) (j:=v) (k:=w) (by rintro rfl;omega) (by rintro rfl;omega)
      (by rintro rfl;omega) k with rfl|rfl|rfl <;> omega
  have ht : a v = 1 := by have := hh i;have := hh j;omega
  exact ⟨fun k => by have := hh k;omega,fun k => by have := hh k;omega,⟨v,ht⟩⟩

variable {P : Finset ℂ} {V : Variation (AffineLine.model P) 3}

theorem exists_shift (h : 0 < V.data.p (whole (AffineLine.Space P))) :
    ∃ m, (V.tateShift m).weight = 0 ∧ Shape (V.tateShift m).label := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (AffineLine.Space P))
  have he := label_sum (V.polarized x x (V.covers x))
  let m := V.weight / 2
  let W := V.tateShift m
  have hw : W.weight = 0 := by change V.weight - 2 * (V.weight / 2) = 0;omega
  have hp := W.polarized x x (W.covers x)
  rw [hw] at hp
  exact ⟨m,hw,shape_of_adjacent hp (W.adjacent_of_positive_period (h.trans_le (V.period_le_shift m _)))⟩

end
end ZilberPink.Fuchsian.SpinSquare
