import ZilberPink.CMExplicitSmall
import ZilberPink.CMExplicitSeparation
import ZilberPink.CMExplicitPartner
import ZilberPink.LegendreModularOrbits
import ZilberPink.CMParameterIndex

/-!
# The discriminant obstruction for a principal reciprocal pair
-/

namespace ZilberPink.Legendre.CM

open Delta
noncomputable section

theorem reciprocal_principal_zero {m n : ℕ} {z w : ℂ} (hz : z ∈ Points m)
    (hw : w ∈ Points n) (hle : n ≤ m)
    (he : (J (principal m)+768-1728)*(J w+768-1728)=1728^2) :
    J (principal m)+768 = 0 := by
  have hn : J (principal m)+768-1728 ≠ 0 := by
    intro ht
    rw [ht,zero_mul] at he
    norm_num at he
  by_cases hm : 7 ≤ m
  · have hp := points_upper (primitivePoints_subset _ (principal_mem_primitivePoints hz))
    obtain ⟨u,hu,hv,hr⟩ := exists_reciprocal_period hp (norm_nome_seven hm)
    have ht : J u = J w := by
      have hh := mul_left_cancel₀ hn (hv.trans he.symm)
      linear_combination hh
    have hi : u ≠ Complex.I := by
      rintro rfl
      rw [J_I,sub_self,mul_zero] at hv
      norm_num at hv
    exact ((disk_separated (points_of_J_eq hu hw ht) hi hm hle).not_ge hr).elim
  rcases index_small hz (by omega) with rfl | rfl
  · exact J_principal_three
  rw [principal_four,J_I,sub_self] at hn
  exact (hn rfl).elim

end
end ZilberPink.Legendre.CM
