import ZilberPink.ArithmeticFrameSplit

namespace ZilberPink.ArithmeticFrame

open Set Function Filter
open scoped Topology
noncomputable section


open MonoidAlgebra
variable {G : Type} [Group G] [Fintype G]

theorem lift_sum {R A : Type*} [CommRing R] [_root_.Ring A] [Algebra R A]
    (ρ : G →* A) (v : MonoidAlgebra R G) :
    lift R A G ρ v = ∑ g, v.coeff g • ρ g := by
  rw [lift_apply]
  exact Finsupp.sum_fintype _ _ (fun _ => zero_smul _ _)

abbrev augmentation (G : Type) [Group G] := lift ℂ ℂ G (1 : G →* ℂ)

theorem augmentation_eq (v : MonoidAlgebra ℂ G) : augmentation G v = ∑ g, v.coeff g := by
  simp [augmentation,lift_sum]

private def avg (G : Type) [Group G] [Fintype G] :=
  (Fintype.card G : ℂ)⁻¹ • ∑ g, of ℂ G g

private theorem aug_avg : augmentation G (avg G) = 1 := by
  simp [avg,augmentation,Fintype.card_ne_zero]

private theorem of_avg (g : G) : of ℂ G g * avg G = avg G := by
  simp only [avg,mul_smul_comm,Finset.mul_sum,← map_mul]
  rw [show ∑ t, of ℂ G (g*t) = ∑ t, of ℂ G t from Equiv.sum_comp (Equiv.mulLeft g) _]

private theorem avg_of (g : G) : avg G * of ℂ G g = avg G := by
  simp only [avg,smul_mul_assoc,Finset.sum_mul,← map_mul]
  rw [show ∑ t, of ℂ G (t*g) = ∑ t, of ℂ G t from Equiv.sum_comp (Equiv.mulRight g) _]

private theorem mul_avg (v : MonoidAlgebra ℂ G) :
    v * avg G = augmentation G v • avg G ∧ avg G * v = augmentation G v • avg G := by
  induction v using MonoidAlgebra.induction_on with
  | hM g => rw [of_avg,avg_of];simp [augmentation]
  | hadd x y hx hy => simp only [map_add,add_mul,mul_add,hx.1,hx.2,hy.1,hy.2,add_smul,and_self]
  | hsmul a x hx => simp [hx.1,hx.2,smul_smul]

private theorem coeff_avg (g : G) : (avg G).coeff g = (Fintype.card G : ℂ)⁻¹ := by
  classical
  simp [avg,coeff_sum,of_apply]
  change ∑ c, (Finsupp.single c (1:ℂ)) g = 1
  simp [Finsupp.single_apply]

/-- Replace only the trivial factor of the split group algebra. -/
def normalize (v : MonoidAlgebra ℂ G) := v + (1-augmentation G v) • avg G

theorem coeff_normalize (v : MonoidAlgebra ℂ G) (g : G) :
    (normalize v).coeff g = v.coeff g + (1 - ∑ i, v.coeff i) * (Fintype.card G : ℂ)⁻¹ := by
  simp [normalize,coeff_avg,augmentation_eq]

theorem augmentation_normalize (v : MonoidAlgebra ℂ G) : augmentation G (normalize v) = 1 := by
  simp [normalize,aug_avg]

theorem normalize_of (g : G) : normalize (of ℂ G g) = of ℂ G g := by
  simp [normalize,augmentation]

theorem normalize_one : normalize (1 : MonoidAlgebra ℂ G) = 1 := by simp [normalize]

theorem normalize_mul (u v : MonoidAlgebra ℂ G) : normalize (u*v) = normalize u * normalize v := by
  unfold normalize
  rw [map_mul,add_mul,mul_add,mul_add,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
    (mul_avg u).1,(mul_avg v).2,(mul_avg (avg G)).1,aug_avg,one_smul]
  module

end
end ZilberPink.ArithmeticFrame
