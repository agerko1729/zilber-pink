import ZilberPink.DiskHeightNumber

/-!
# Identification with the usual projective height over a number field
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction Separation
noncomputable section

namespace FieldCover

namespace Heights
variable {R : Type}

open NumberField
open scoped NumberField
variable [CommRing R] {K : Type} [Field K] [NumberField K]

theorem Form.local_max (t : Form R) (φ : R → ℝ) (hn : ∀ x, 0 ≤ φ x) (ho : φ 1 = 1)
    (hm : ∀ x y, φ (x*y) = φ x * φ y) :
    (⨆ x : t.entries, φ x.val) = Real.exp (t.value φ) := by
  have h := t.greatest φ hn ho hm
  have he : Set.range (fun x : t.entries => φ x.val) = φ '' (t.entries : Set R) := by
    ext b
    exact ⟨fun ⟨x,hx⟩ => ⟨x,x.2,hx⟩,fun ⟨x,hx,h⟩ => ⟨⟨x,hx⟩,h⟩⟩
  rw [iSup,he,h.csSup_eq]

theorem arithmetic_eq (ψ : R →+* K) (t : Form R) :
    arithmetic ψ t = Height.logHeight (fun x : t.entries => ψ x.val) / Module.finrank ℚ K := by
  let x := fun v : t.entries => ψ v.val
  have hx : x ≠ 0 := by
    intro h
    have := congrFun h ⟨1,t.one_mem⟩
    simp [x] at this
  let f := fun (σ : K →+* ℂ) => t.value (fun y => ‖σ (ψ y)‖)
  let g := fun (v : FinitePlace K) => t.value (fun y => v (ψ y))
  have hi (σ : K →+* ℂ) : (⨆ j, InfinitePlace.mk σ (x j)) = Real.exp (f σ) :=
    t.local_max (fun y => ‖σ (ψ y)‖) (fun _ => norm_nonneg _) (by simp) (by simp)
  have hf (v : FinitePlace K) : (⨆ j, v (x j)) = Real.exp (g v) :=
    t.local_max (fun y => v (ψ y)) (fun _ => v.1.nonneg _) (by simp) (by simp)
  have hh : Height.mulHeight x = Real.exp (∑ σ, f σ) * ∏ᶠ v, Real.exp (g v) := by
    rw [NumberField.mulHeight_eq hx,LineApprox.prod_infinite]
    simp only [hi,hf,Real.exp_sum]
  have hz : (∏ᶠ v, Real.exp (g v)) ≠ 0 := fun h => (Height.mulHeight_pos x).ne' (by rw [hh,h,mul_zero])
  change ((∑ σ, f σ) + ∑ᶠ v, g v) / _ = Height.logHeight x / _
  rw [Height.logHeight_eq_log_mulHeight,hh,Real.log_mul (Real.exp_ne_zero _) hz,Real.log_finprod (fun _ => Real.exp_pos _)]
  simp only [Real.log_exp]

end Heights
end FieldCover
end
end ZilberPink.Precision.DiskMoments
