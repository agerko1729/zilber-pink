import ZilberPink.SchneiderPeriods

/-! Quadratic growth of a planar lattice inside growing disks. -/

namespace ZilberPink.Schneider

open Module
noncomputable section

theorem exists_lattice_disks (L : PeriodPair) (R : ℝ) :
    ∃ c : ℕ, ∀ n : ℕ, 1 ≤ n → ∃ s : Finset ℂ,
      (∀ z, z ∈ s ↔ z ∈ L.lattice ∧ ‖z‖ ≤ R * n) ∧ s.card ≤ c*n^2 := by
  let F := L.basis.equivFun.toLinearMap.toContinuousLinearMap
  let g := fun t : ℤ × ℤ => (t.1:ℂ)*L.ω₁ + t.2*L.ω₂
  have he (i j : ℤ) : F (g (i,j)) = ![(i:ℝ),(j:ℝ)] := by
    change L.basis.equivFun (g (i,j)) = _
    apply L.basis.equivFun.symm.injective
    rw [LinearEquiv.symm_apply_apply,Basis.equivFun_symm_apply,Fin.sum_univ_two]
    simp [g,Complex.real_smul]
  obtain ⟨k,hk⟩ := exists_nat_ge (‖F‖*R)
  refine ⟨(2*k+1)^2,fun n hn => ?_⟩
  let a := Finset.Icc (-(↑(k*n):ℤ)) (↑(k*n):ℤ)
  let t := (a ×ˢ a).image g
  let s := t.filter (fun z => ‖z‖ ≤ R*n)
  have ha (i : ℤ) (hi : ‖(i:ℝ)‖ ≤ (k:ℝ)*n) : i ∈ a := by
    have hh : |i| ≤ ↑(k*n) := by rw [Real.norm_eq_abs] at hi; exact_mod_cast hi
    exact Finset.mem_Icc.mpr (abs_le.mp hh)
  refine ⟨s,fun z => ?_,?_⟩
  · rw [Finset.mem_filter]
    constructor
    · rintro ⟨h,hz⟩
      obtain ⟨⟨i,j⟩,_,rfl⟩ := Finset.mem_image.mp h
      exact ⟨PeriodPair.mem_lattice.mpr ⟨i,j,rfl⟩,hz⟩
    rintro ⟨h,hz⟩
    obtain ⟨i,j,heq⟩ := PeriodPair.mem_lattice.mp h
    change g (i,j) = z at heq
    have hh : ‖F z‖ ≤ (k:ℝ)*n := by
      calc
        _ ≤ ‖F‖*‖z‖ := F.le_opNorm _
        _ ≤ ‖F‖*(R*n) := mul_le_mul_of_nonneg_left hz (norm_nonneg _)
        _ ≤ _ := by rw [← mul_assoc];exact mul_le_mul_of_nonneg_right hk (Nat.cast_nonneg _)
    rw [← heq,he] at hh
    refine ⟨Finset.mem_image.mpr ⟨(i,j),Finset.mem_product.mpr ⟨?_,?_⟩,heq⟩,hz⟩
    · exact ha i ((norm_le_pi_norm ![(i:ℝ),(j:ℝ)] 0).trans hh)
    exact ha j ((norm_le_pi_norm ![(i:ℝ),(j:ℝ)] 1).trans hh)
  have hcard : a.card ≤ (2*k+1)*n := by
    rw [show a.card = 2*(k*n)+1 by unfold a;rw [Int.card_Icc];omega,add_mul,one_mul,mul_assoc]
    exact Nat.add_le_add_left hn _
  calc
    _ ≤ t.card := Finset.card_filter_le _ _
    _ ≤ (a ×ˢ a).card := Finset.card_image_le
    _ = a.card^2 := by rw [Finset.card_product,pow_two]
    _ ≤ _ := by rw [← mul_pow];gcongr

end
end ZilberPink.Schneider
