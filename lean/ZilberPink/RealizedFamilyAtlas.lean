import ZilberPink.RealizedFamilySystem

/-!
# Integral transition functions from the loop subgroup
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace RealizedFamily

open PathCover AffineLine Infinitesimal BoundaryFamily Matrix
variable {P : Finset ℂ} {r : ℕ} {A : ℂ → Mat r} {L : Mat r} {x : punctured P}
    {Γ : Subgroup (RationalChange r)} {Q : Matrix (Fin r) (Fin r) ℚ}
    {a : Fin r → ℤ} {w : ℤ} {B : ℂ → Mat r}

namespace PositiveSystem

variable (H : PositiveSystem A B x L Γ w a Q) {i j k y : Space P}

def integers (T : Mat r) : Matrix (Fin r) (Fin r) ℤ := by
  classical
  exact fun i j => if h : ∃ n : ℤ, (n:ℂ) = T i j then h.choose else 0

theorem map_inj {U V : Matrix (Fin r) (Fin r) ℤ} (h : U.map (Int.castRingHom ℂ) = V.map (Int.castRingHom ℂ)) :
    U = V := by
  ext i j
  have he : (U i j:ℂ) = (V i j:ℂ) := congrArg (fun Z : Mat r => Z i j) h
  exact Int.cast_injective he

def change (i j y : Space P) := integers (H.comparison i j (coord y))

theorem cast_change (hi : y ∈ H.patch i) (hj : y ∈ H.patch j) :
    (H.change i j y).map (Int.castRingHom ℂ) = H.comparison i j (coord y) := by
  obtain ⟨e,he,hh⟩ := H.comparison_mem i j hi hj
  rw [change,hh]
  ext s t
  have ht := (H.integral e he).1 s t
  change ((integers e.l s t:ℤ):ℂ) = _
  rw [integers,dif_pos ht]
  exact ht.choose_spec

theorem self (hi : y ∈ H.patch i) : H.change i i y = 1 := by
  apply map_inj
  rw [H.cast_change hi hi,comparison,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (H.det i hi))]
  simp

theorem cocycle (hi : y ∈ H.patch i) (hj : y ∈ H.patch j) (hk : y ∈ H.patch k) :
    H.change i j y * H.change j k y = H.change i k y := by
  apply map_inj
  rw [Matrix.map_mul,H.cast_change hi hj,H.cast_change hj hk,H.cast_change hi hk,
    comparison,comparison,comparison,mul_assoc,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (H.det j hj))]

theorem locallyConstant (hi : y ∈ H.patch i) (hj : y ∈ H.patch j) :
    (model P).Near y (fun z => H.change i j z = H.change i j y) := by
  let M := H.comparison i j (coord y)
  have h₁ : ∀ᶠ t in 𝓝 (coord y), LinearAt A (fun z => H.frame i z * M) t := by
    filter_upwards [(H.localFrame i).isOpen.eventually_mem hi] with t ht
    exact (((H.localFrame i).solves _ ht).mul_const M).congr_deriv (mul_assoc _ _ _)
  have h₂ : ∀ᶠ t in 𝓝 (coord y), LinearAt A (H.frame j) t :=
    ((H.localFrame j).isOpen.eventually_mem hj).mono (fun _ h => (H.localFrame j).solves _ h)
  have he : H.frame i (coord y) * M = H.frame j (coord y) :=
    mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (H.det i hi))
  have ht := (linearTable H.analytic).unique (x := ⟨_,coord_notMem y⟩) h₁ h₂ he
  refine ((near_coord (x := y) ht).and (H.openPatch i hi)).mono fun z hz => ?_
  change integers ((H.frame i (coord z))⁻¹ * H.frame j (coord z)) = integers M
  rw [← hz.1,nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr (H.det i hz.2))]

end PositiveSystem

end RealizedFamily
end
end ZilberPink.Fuchsian
