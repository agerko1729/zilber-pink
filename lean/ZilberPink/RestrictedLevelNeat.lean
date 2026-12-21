import ZilberPink.RestrictedLevelEigenvalues
import ZilberPink.RestrictedLevelSubgroup
import ZilberPink.ConnectedLevelData

/-! Neatness in the faithful rational matrix representation. -/

namespace ZilberPink.Coordinates

open PrincipalLevel
noncomputable section
variable {r : ℕ}

private def realizedUnits (l : ℕ) : Subgroup ℂˣ where
  carrier := {z | Realized l (z : ℂ) ∧ Realized l (↑z⁻¹ : ℂ)}
  one_mem' := ⟨Realized.one _,by simp [Realized.one]⟩
  mul_mem' {a b} ha hb := ⟨ha.1.mul hb.1,by rw [mul_inv_rev]; exact hb.2.mul ha.2⟩
  inv_mem' ha := ⟨ha.2,by rw [inv_inv]; exact ha.1⟩

theorem neatLevel_of_principal {Γ : Subgroup (RationalChange r)} {l : ℕ} (hl : l = 3 ∨ l = 4)
    (hΓ : ∀ e ∈ Γ, e.Principal l) : NeatLevel Γ := by
  intro e he z hz ht
  have hs : e.eigenvalueGroup ≤ realizedUnits l := by
    apply (Subgroup.closure_le _).mpr
    rintro c ⟨v,hv,hc⟩
    obtain ⟨A,hA,hL⟩ := hΓ _ he
    obtain ⟨B,hB,hM⟩ := hΓ _ (Γ.inv_mem he)
    refine ⟨⟨r,A,hL,v,hv,hA.symm ▸ hc⟩,r,B,hM,v,hv,?_⟩
    rw [hB,RationalChange.inv_l]
    have hh : (c : ℂ) • e.v.mulVec v = v := by
      rw [← Matrix.mulVec_smul,← hc,Matrix.mulVec_mulVec,e.vl,Matrix.one_mulVec]
    calc
      _ = (↑c⁻¹ : ℂ) • ((c : ℂ) • e.v.mulVec v) := by simp [smul_smul]
      _ = _ := by rw [hh]
  obtain ⟨k,hk,heq⟩ := ht.exists_pow_eq_one
  apply Units.ext
  exact (hs hz).1.eq_one hl hk (congrArg Units.val heq)

end
end ZilberPink.Coordinates
