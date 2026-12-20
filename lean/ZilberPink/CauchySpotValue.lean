import ZilberPink.CauchySpotTest
import ZilberPink.CauchyLocalValue

/-!
# A prescribed coordinate in a local solution
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

namespace CauchySystem

open Energy MeasureTheory
open scoped ContDiff

variable {ι : Type} [Fintype ι] {C : Coeff plane ι} (T : Current C)
  {x : ℂ} {f g : Test plane ι}

variable (i : ι) (B : Spot plane x) (hB : ∀ j z, B.bump z * (C i j).val z = 0)
  (P : Spot plane x) (hP : ∀ z ∈ P.set, B.bump z = 1 ∧ B.test z = 0)

include hB hP in
theorem prescribe : ∃ T : Current C, ∀ (u : Fields ι) (b : ℂ),
    (∀ᶠ z in 𝓝 x, Solves C u z) → (∀ z ∈ P.set, Solves C u z ∧ u i z = b) →
    T.value u x = (∫ z, P.test z ∂plane.area) * b := by
  obtain ⟨T,hT⟩ := exists_current C i B.selector hB
  refine ⟨T,fun u b hu hh => ?_⟩
  have h : ∀ z ∈ P.set, Solves C u z := fun z hz => (hh z hz).1
  let f := localized P h
  have hf := localized_rep P h
  have hd : Clear (op C f) x := hf.clear hu
  rw [T.value_of_rep hu hf,T.value_eq hd (coordinate_kernel C f x hd)]
  have ht := hT f hd
  change T.val (kernelTest C f x hd) = _ at ht
  rw [ht,pairing_eq,pairing_eq]
  have he (z) : B.bump z * (kernelTest C f x hd i).val z = P.test z * b := by
    rw [show (kernelTest C f x hd i).val z = _ from localized_kernel P h hd i z]
    by_cases hz : z ∈ P.set
    · rw [(hP z hz).1,(hh z hz).2,one_mul]
    simp [P.test_zero (.inl hz)]

  have hz (z) : B.test z * (f i).val z = 0 := by
    by_cases h' : z ∈ P.set
    · rw [(hP z h').2,zero_mul]
    change B.test z * (P.bump z * u i z) = _
    rw [image_eq_zero_of_notMem_tsupport (fun ht => h' (P.supported ht)),zero_mul,mul_zero]
  change (∫ z, B.bump z * (kernelTest C f x hd i).val z ∂plane.area) +
    (∫ z, B.test z * (f i).val z ∂plane.area) = _
  simp only [he,hz,integral_zero,add_zero,integral_mul_const]

end CauchySystem
end
end ZilberPink.RiemannCover
