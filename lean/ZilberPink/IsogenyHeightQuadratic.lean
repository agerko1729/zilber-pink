import ZilberPink.IsogenyHeightIndex
import ZilberPink.IsogenyHeightClass

/-!
# The determinant of a match between two quadratic periods

A polynomial in their primitive discriminants bounds the
least positive determinant. This estimate needs no assumption
that the two CM fields are distinct.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates CM
noncomputable section
open Factors HodgeSum UpperCharts Tensor PlaneGraph

variable {x y : ℂ}

theorem exceptional_of_match (hx : x ∈ exceptional) (hy : y ∉ twice) (hm : PeriodMatch x y) : y ∈ exceptional := by
  have hX := (Patch.pick x).positive_value (Patch.covers hx.1 hx.2.1)
  have hY := (Patch.pick y).positive_value (mem_pick hy)
  let P := (Decomposition.single (I:=Unit) hX).plus (Decomposition.single (I:=Unit) hY)
  have hh : y ≠ 0 ∧ y ≠ 1 := by simpa [twice] using hy
  refine ⟨hh.1,hh.2,?_⟩
  by_contra h
  exact P.related_active (i:=Sum.inr ()) (j:=Sum.inl ()) h hm hx.2.2

private theorem reduced_grade {x : ℂ} {m d : ℕ} (h : x ∈ parameterPoints m) (hd : 2 ≤ d) (hm : m ≤ d) :
    ∃ u : ℂ, 0 < u.im ∧ Delta.J u+768 = jInvariant x ∧ Related ((Patch.pick x).value x) u ∧
      GradeCost (grade 1 label (splitting u)) (d^3) := by
  obtain ⟨a,b,c,he⟩ := primitivePoints_subset _ h.2
  obtain ⟨g,i,j,k,he',hi,hj,hk⟩ := he.exists_reduced
  have hg : 0 < (g:MatZ).det := by rw [g.property]; exact zero_lt_one
  refine ⟨_,he'.upper,?_,⟨modularChange g,(frac_eq_iff_matches hg he.upper).mp rfl⟩,
    (he'.grade_bound hi hj hk).mono ?_⟩
  · rw [Delta.modular_J.frac g he.upper]
    exact Delta.J_patch _ (Patch.covers h.1.1 h.1.2.1)
  rw [show d^3 = d*d^2 by ring]
  exact Nat.mul_le_mul hd (Nat.pow_le_pow_left hm _)

theorem matchIndex_discriminants :
    ∃ N : ℕ, ∀ {d m n : ℕ}, 2 ≤ d → m ≤ d → n ≤ d → ∀ {x y : ℂ},
      x ∈ parameterPoints m → y ∈ parameterPoints n → matchIndex x y ≤ d^N := by
  let a := Fin.append label label
  let f := basisFormats 4 (MatrixWords.characterDegree 1 a)
  obtain ⟨C,t,hC,ht⟩ := uniform_basisHeight_of_grade_span 4 f.1 f.2
  obtain ⟨k,hk⟩ := absorb_constant C (13*t)
  obtain ⟨N,hN⟩ := small_match_of_height a k
  refine ⟨N,fun {d m n} hd hm hn {x y} hx hy => ?_⟩
  have he : 0 < matchIndex x y ↔ PeriodMatch x y :=
    matchIndex_pos_iff (by simp [twice,hx.1.1,hx.1.2.1]) (by simp [twice,hy.1.1,hy.1.2.1])
  by_cases hxy : PeriodMatch x y
  swap
  · have h := mt he.mp hxy
    omega
  obtain ⟨z,hz,hJz,hrz,hsz⟩ := reduced_grade hx hd hm
  obtain ⟨w,hw,hJw,hrw,hsw⟩ := reduced_grade hy hd hn
  let B := block (splitting z) (splitting w)
  let P := (Decomposition.single (I:=Unit) hz).plus (Decomposition.single (I:=Unit) hw)
  have hp := (polarized hz).block (polarized hw)
  have hg : GradeCost (grade 1 a B) (d^6) := by
    rw [grade_block _ _ _ (polarized hz).basis (polarized hw).basis,show d^6 = d^3*d^3 by ring]
    exact hsz.block hsw
  obtain ⟨I,T,hs,hT⟩ := hg.generators hp
  have hh : pointBasisHeight 1 a B ≤ d^k := by
    apply hk hd
    have h₁ : 1+(↑(d^6):ℝ)^2 ≤ (d:ℝ)^13 := by
      exact_mod_cast absorb_one hd (show (d^6)^2 ≤ d^12 from (pow_mul d 6 2).symm.le)
    rw [pow_mul]
    exact (ht hp T hs _ (sq_nonneg _) hT).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) h₁ _) hC.le)
  obtain ⟨l,hl,hl',hh⟩ := hN hd hp hh P ((indexed_single hz).plus (indexed_single hw))
    (i:=Sum.inl ()) (j:=Sum.inr ()) ((hrz.symm.trans hxy).trans hrw)
  have h := (correspondence_iff_matches hl hz hw).mpr hh
  rw [hJz,hJw] at h
  exact (show matchIndex x y ≤ l from Nat.sInf_le ⟨hl,h⟩).trans hl'

end
end ZilberPink.Legendre.IsogenyHeight
