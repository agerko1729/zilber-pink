import ZilberPink.ABLBasis

/-!
# Uniform rank bound for the dyadic function lattice
-/

namespace ZilberPink.DyadicOrbit.MatrixRows

open Function Module
noncomputable section

variable {Γ : Type} [Group Γ] {r : ℕ} (τ : Γ →* Matrix (Fin r) (Fin r) ℤ_[2]) (d : ℕ)

theorem finrank_le_monomials : finrank ℤ_[2] (lattice τ d) ≤ (d+1)^(r*r) := by
  obtain ⟨v,hv,hi⟩ := exists_monomials τ d
  have hb (i) (a : Fin r × Fin r) : v i a ≤ d := by
    by_cases h : v i a = 0
    · rw [h]
      exact Nat.zero_le _
    exact (Finset.single_le_sum (fun s _ => Nat.zero_le (v i s)) (Finsupp.mem_support_iff.mpr h)).trans (hv i)
  let g (i : Fin (finrank ℤ_[2] (lattice τ d))) (a : Fin r × Fin r) : Fin (d+1) :=
    ⟨v i a,Nat.lt_succ_of_le (hb i a)⟩
  have h : Injective g := by
    intro i j he
    have he' : v i = v j := Finsupp.ext fun a => congrArg Fin.val (congrFun he a)
    apply hi.injective
    exact congrArg (fun a => fun x => MvPolynomial.eval₂ (algebraMap ℚ ℚ_[2])
      (coordinates ((τ x).map (algebraMap ℤ_[2] ℚ_[2]))) (MvPolynomial.monomial a 1)) he'
  simpa only [Fintype.card_fun,Fintype.card_prod,Fintype.card_fin] using Fintype.card_le_of_injective g h

end
end ZilberPink.DyadicOrbit.MatrixRows
