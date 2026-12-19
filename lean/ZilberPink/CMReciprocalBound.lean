import ZilberPink.CMFiniteBounds
import ZilberPink.CMSeparateInvariant

/-!
# Bounding a coordinate of a translated reciprocal relation
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

def Reciprocal (a b c x y : ℂ) : Prop :=
  (jInvariant x - jInvariant a) * (jInvariant y - jInvariant b) = c

theorem reciprocal_controls (a : ℂ) {b c : ℂ} (hb : b ∈ exceptional) (hc : c ≠ 0) :
    Controls (Reciprocal a b c) := by
  obtain ⟨A,hA,h⟩ := inverse_j_bound hb
  refine ⟨‖jInvariant a‖ + ‖c‖ * A,6,by positivity,fun x _ y hy he => ?_⟩
  have hn : jInvariant y - jInvariant b ≠ 0 := right_ne_zero_of_mul (he.symm ▸ hc)
  have ht : jInvariant x = jInvariant a + c * (jInvariant y - jInvariant b)⁻¹ := by
    rw [← he,mul_assoc,mul_inv_cancel₀ hn,mul_one]
    ring
  have hm : (1 : ℝ) ≤ discIndex y := Nat.one_le_cast.mpr (parameterPoints_pos (mem_discIndex hy))
  rw [ht,add_mul,mul_assoc]
  apply (norm_add_le ..).trans
  rw [norm_mul]
  exact add_le_add (le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ hm))
    (mul_le_mul_of_nonneg_left (h (mem_discIndex hy)) (norm_nonneg _))

theorem Reciprocal.map {a b c x y : ℂ} (h : Reciprocal a b c x y) (σ : ℂ ≃+* ℂ) :
    Reciprocal (σ a) (σ b) (σ c) (σ x) (σ y) := by
  unfold Reciprocal at *
  simpa only [map_mul,map_sub,map_jInvariant] using congrArg σ h

theorem reciprocal_controls_conjugates {a b c : ℂ} (ha : a ∈ exceptional) (hb : b ∈ exceptional)
    (hc : c ≠ 0) (hi : IsAlgebraic ℚ c) :
    Controls (fun x y => ∃ σ : ℂ ≃+* ℂ, Reciprocal (σ a) (σ b) (σ c) x y) := by
  let U := range fun σ : ℂ ≃+* ℂ => (σ a,σ b,σ c)
  have hu : U.Finite := ((finite_conjugates (exceptional_algebraic ha)).prod
    ((finite_conjugates (exceptional_algebraic hb)).prod (finite_conjugates hi))).subset (by
      rintro _ ⟨σ,rfl⟩
      exact ⟨⟨σ,rfl⟩,⟨σ,rfl⟩,⟨σ,rfl⟩⟩)
  have h := Controls.family hu (fun u => Reciprocal u.1 u.2.1 u.2.2) (by
    rintro _ ⟨σ,rfl⟩
    exact reciprocal_controls _ (exceptional_stable hb σ) (by simpa using hc))
  exact h.mono fun _ _ ⟨σ,hσ⟩ => ⟨_,⟨σ,rfl⟩,hσ⟩
end
end ZilberPink.Legendre
