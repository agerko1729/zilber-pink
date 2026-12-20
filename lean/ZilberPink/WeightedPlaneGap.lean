import ZilberPink.WeightedPlaneSquares

/-!
# Vanishing of the integrated square difference
-/

namespace ZilberPink.RiemannCover.WeightedPlane

open Function Set Filter MeasureTheory Energy
noncomputable section

variable {Ω : Type} [TopologicalSpace Ω] {A : PlaneAtlas Ω}

def D (v : ℂ × ℂ) (f : tests A) : tests A := (2 : ℂ)⁻¹ • diff A v f

theorem D_apply (v : ℂ × ℂ) (f : tests A) (x : Ω) : (D v f).val x = W A v f.val x / 2 :=
  (div_eq_inv_mul ..).symm

def defect (N : ℕ) (f : tests A) (x : Ω) : ℝ :=
  gap N (A.proj x) ((D plus f).val x) ((D minus f).val x) (f.val x)

theorem defect_succ (N : ℕ) (f : tests A) (x : Ω) :
    defect (N+1) f x = defect N f x + defect N (times (Field.proj A) f) x := by
  let F := times (Field.proj A) f
  have hp : (D plus F).val x = A.proj x * (D plus f).val x := by
    rw [D_apply,D_apply,show F.val = A.proj * f.val from rfl,W_mul plus (Field.proj A) f.property.1,
      W_plus_proj,zero_mul,zero_add,Pi.mul_apply,mul_div_assoc]
  have hm : (D minus F).val x = f.val x + A.proj x * (D minus f).val x := by
    rw [D_apply,D_apply,show F.val = A.proj * f.val from rfl,W_mul minus (Field.proj A) f.property.1,
      W_minus_proj,Pi.add_apply,Pi.mul_apply,Pi.mul_apply]
    change (2 * f.val x + A.proj x * W A minus f.val x) / 2 = _
    ring
  change defect (N+1) f x = defect N f x + defect N F x
  rw [defect,defect,defect,hp,hm,gap_succ]
  rfl

variable [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω]

theorem integrable_test_sq (f : tests A) {g : Ω → ℝ} (hg : Continuous g) :
    Integrable (fun x => g x * ‖f.val x‖^2) A.area :=
  integrable_sq f.property.1.continuous f.property.2 hg

theorem integrable_plus (N : ℕ) (f : tests A) :
    Integrable (fun x => h (A.proj x)^N * ‖(D plus f).val x‖^2) A.area :=
  integrable_test_sq _ ((continuous_h.comp A.cont).pow N)

theorem integrable_mass (N : ℕ) (f : tests A) :
    Integrable (fun x => h (A.proj x)^N / h (A.proj x)^2 * ‖f.val x‖^2) A.area :=
  integrable_test_sq f (((continuous_h.comp A.cont).pow N).div ((continuous_h.comp A.cont).pow 2)
    (fun _ => pow_ne_zero _ (h_ne _)))

theorem integrable_minus (N : ℕ) (f : tests A) :
    Integrable (fun x => h (A.proj x)^N * ‖(D minus f).val x + N * star (A.proj x) * f.val x / h (A.proj x)‖^2)
      A.area := by
  let g : Ω → ℂ := fun x => (N : ℂ) * star (A.proj x) / h (A.proj x)
  have hg : Continuous g := (continuous_const.mul A.cont.star).div
    (Complex.continuous_ofReal.comp (continuous_h.comp A.cont)) (fun _ => Complex.ofReal_ne_zero.mpr (h_ne _))
  have he (x : Ω) : (N : ℂ) * star (A.proj x) * f.val x / h (A.proj x) = g x * f.val x := by unfold g; ring
  simp_rw [he]
  exact integrable_sq ((D minus f).property.1.continuous.add (hg.mul f.property.1.continuous))
    ((D minus f).property.2.add f.property.2.mul_left) ((continuous_h.comp A.cont).pow N)

theorem integrable_defect (N : ℕ) (f : tests A) : Integrable (defect N f) A.area :=
  ((integrable_plus N f).sub (integrable_minus N f)).sub ((integrable_mass N f).const_mul N)

theorem integral_defect (N : ℕ) (f : tests A) : (∫ x, defect N f x ∂A.area) = 0 := by
  induction N generalizing f with
  | zero =>
    have hi (v : ℂ × ℂ) : Integrable (fun x => ‖(D v f).val x‖^2) A.area := by
      simpa only [one_mul] using integrable_test_sq (D v f) (g := fun _ => 1) continuous_const
    simp only [defect,gap,pow_zero,one_mul,Nat.cast_zero,zero_mul,zero_div,add_zero,sub_zero]
    rw [integral_sub (hi plus) (hi minus),← norm_lp_sq,← norm_lp_sq]
    simp only [D,map_smul,norm_smul,norm_diff plus,minus,sub_self]
  | succ n ih =>
    simp_rw [defect_succ]
    rw [integral_add (integrable_defect n f) (integrable_defect n _),ih,ih,zero_add]

end
end ZilberPink.RiemannCover.WeightedPlane
