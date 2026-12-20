import ZilberPink.GaugeFamilyCongruence
import ZilberPink.FlatFormVariation
import ZilberPink.ArithmeticKernel

/-!
# Symmetry type of forms in an arithmetic relation chart
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FormCorrection

open Matrix
variable {r : ℕ} {A B D Q U X Y : Mat r}

def gram (A Q : Mat r) := A.transpose*Q*A

theorem parity.congr (h : parity Q U) (A B : Mat r) : parity (gram A Q) (gram B U) := by
  rcases h with ⟨h,h'⟩|⟨h,h'⟩
  · left
    simp only [gram,transpose_mul,transpose_transpose,h,h',mul_assoc,and_self]
  right
  simp only [gram,transpose_mul,transpose_transpose,h,h',mul_neg,neg_mul,mul_assoc,and_self]

theorem parity.left (h : parity Q U) (A : Mat r) : parity (gram A Q) U := by
  simpa only [gram,transpose_one,one_mul,mul_one] using h.congr A 1

theorem polarized {P : Finset ℂ} (V : Variation (AffineLine.model P) r) (x : AffineLine.Space P) :
    (FlatForm.Q V x).det ≠ 0 ∧ parity (FlatForm.Q V x) (FlatForm.Q V x) := by
  have h := V.polarized x x (V.covers x)
  have hd : (FlatForm.Q V x).det ≠ 0 := by
    change ((algebraMap ℚ ℂ).mapMatrix (V.Q x)).det ≠ 0
    rw [← RingHom.map_det,map_ne_zero]
    exact h.nondegenerate
  refine ⟨hd,?_⟩
  have hq : (-1:ℚ)^V.weight * (-1:ℚ)^V.weight = 1 := by rw [← mul_zpow]; norm_num
  rcases mul_self_eq_one_iff.mp hq with he|he
  · have hh : (FlatForm.Q V x).transpose = FlatForm.Q V x := by
      ext i j
      change (algebraMap ℚ ℂ) (V.Q x j i) = (algebraMap ℚ ℂ) (V.Q x i j)
      rw [h.parity j i,he,one_mul]
    exact Or.inl ⟨hh,hh⟩
  have hh : (FlatForm.Q V x).transpose = -FlatForm.Q V x := by
    ext i j
    change (algebraMap ℚ ℂ) (V.Q x j i) = -(algebraMap ℚ ℂ) (V.Q x i j)
    rw [h.parity j i,he,neg_one_mul,map_neg]
  exact Or.inr ⟨hh,hh⟩

open ArithmeticKernel

theorem parity.nearby {n h : ℕ} {p : Vec h} {C : Specialization.Chart p n} {G : Vec n → Mat r}
    (hG : ArithmeticKernel.Regular C G) (h : parity (G 0) Q) : ∀ᶠ t in 𝓝 0, parity (G t) Q := by
  rcases h with ⟨h,h'⟩|⟨h,h'⟩
  · have hd (i j : Fin r) := (regular_sub (hG j i) (hG i j)).eventually_zero C.relations
      (sub_eq_zero.mpr (congrFun (congrFun h i) j))
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hd i)] with t ht
    exact Or.inl ⟨Matrix.ext fun i j => sub_eq_zero.mp (ht i j),h'⟩
  have hd (i j : Fin r) := ((hG j i).add (hG i j)).eventually_zero C.relations
    (add_eq_zero_iff_eq_neg.mpr (congrFun (congrFun h i) j))
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hd i)] with t ht
  exact Or.inr ⟨Matrix.ext fun i j => add_eq_zero_iff_eq_neg.mp (ht i j),h'⟩

end FormCorrection
end
end ZilberPink.Fuchsian
