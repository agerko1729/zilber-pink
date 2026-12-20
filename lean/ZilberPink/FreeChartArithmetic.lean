import ZilberPink.FreeChartLift

/-!
# Approximating a marking without changing algebraic coefficients
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace FreeCoordinates

open Specialization MvPolynomial
local notation "K" => algebraicClosure ℚ ℂ
variable {h n : ℕ} (I : Finset (Fin h)) {p x y z : Vec h}

variable {I} {C : Specialization.Chart p n} {a : Vec n}

theorem fixed_of_specializes (hx : Specialization.Specializes x y)
    {i : Fin h} (hi : IsAlgebraic ℚ (x i)) : x i = y i := by
  let b : K := ⟨x i,mem_algebraicClosure_iff.mpr hi⟩
  have he : (algebraMap K ℂ) b = x i := rfl
  have hh := hx (X i - MvPolynomial.C b)
  simp only [eval₂_sub,eval₂_X,eval₂_C,he,sub_self,sub_eq_zero] at hh
  exact (hh True.intro).symm

/-- Algebraic coordinates can be kept fixed while approximating
the remaining ones inside the original chart. -/
theorem Good.approx (ha : Good C a) (h : ∀ i, i ∉ I → IsAlgebraic ℚ (C.g a i)) :
    ∃ᶠ b in 𝓝 a, (∀ i, IsAlgebraic ℚ (C.g b i)) ∧ Same I (C.g a) (C.g b) := by
  intro hn
  have ht := (retract_continuous C).tendsto (C.g a)
  rw [ha.2.1] at ht
  obtain ⟨y,⟨hr,hb⟩,hy,he⟩ := mem_closure_iff_nhds.mp (algebraic_dense (C.g a)) _
    (ha.2.2.2.and (ht.eventually hn))
  have hh := hr (fun p hp => he p (ha.2.2.1.self_of_nhds p hp))
  apply hb
  rw [hh]
  exact ⟨hy,fun i hi => fixed_of_specializes he (h i hi)⟩

end FreeCoordinates
end
end ZilberPink.Coordinates
