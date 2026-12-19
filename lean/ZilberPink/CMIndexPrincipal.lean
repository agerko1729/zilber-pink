import ZilberPink.CMIndexFirst
import ZilberPink.CMIndexEquation
import ZilberPink.CMIndexReturns
import ZilberPink.CMExplicitSmall

/-!
# Two Galois-conjugate principal periods have the same discriminant
-/

namespace ZilberPink.Legendre.CM

open Delta
noncomputable section

variable {m n : ℕ} (hm : principal m ∈ Points m) (hn : principal n ∈ Points n)
include hm

private theorem fixed_of_small (σ : ℂ ≃+* ℂ) (hs : m < 7) :
    σ (J (principal m)) = J (principal m) := by
  rcases index_small hm hs with rfl | rfl
  · rw [show J (principal 3) = -768 by linear_combination J_principal_three,map_neg,map_ofNat]
  rw [principal_four,show J Complex.I = 960 by linear_combination J_I,map_ofNat]

include hn

theorem principal_J_injective (he : J (principal m) = J (principal n)) : m = n :=
  le_antisymm (principal_index_le (points_of_J_eq (points_upper hm) hn he))
    (principal_index_le (points_of_J_eq (points_upper hn) hm he.symm))

theorem principal_conjugate_eq {σ : ℂ ≃+* ℂ} (he : σ (J (principal m)) = J (principal n)) :
    m = n := by
  by_cases hm' : m < 7
  · exact principal_J_injective hm hn ((fixed_of_small hm σ hm').symm.trans he)
  by_cases hn' : n < 7
  · exact principal_J_injective hm hn (σ.injective (he.trans (fixed_of_small hn σ hn').symm))
  obtain ⟨k,p,hp,hk,hf⟩ := principal_coeffs hm
  obtain ⟨l,q,hq,hl,hg⟩ := principal_coeffs hn
  have hk' : 1 < k := by omega
  have hl' : 1 < l := by omega
  have h₁ := points_upper hm
  have h₂ := points_upper hn
  have hh {N : ℕ} (hN : 0 < N) := returns_map_iff hN h₁ h₂ he
  have hv : k = l := by
    apply le_antisymm
    · have ht := (hh (show 0 < l by omega)).mpr (returns_first h₂ hg hl')
      exact ht.lower (by omega) h₁ hf hk' hp
    have ht := (hh (show 0 < k by omega)).mp (returns_first h₁ hf hk')
    exact ht.lower (by omega) h₂ hg hl' hq
  subst l
  have ht := hh (show 0 < k+1 by omega)
  rw [returns_succ_iff h₁ hf hk' hp,returns_succ_iff h₂ hg hl' hq] at ht
  omega

end
end ZilberPink.Legendre.CM
