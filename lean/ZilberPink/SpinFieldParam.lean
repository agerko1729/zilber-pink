import ZilberPink.SpinFieldFrame

/-!
# Transporting the horizontal correction to any local marking
-/

namespace ZilberPink.Fuchsian.SpinSquare.PointField

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
open scoped Matrix.Norms.Frobenius
open Matrix AffineLine PlaneVariation
variable {P : Finset ℂ} {V : Variation (model P) 3} {A : ℂ → Mat 3} {C : Realization V A}

open Infinitesimal
variable {j : Fin 3} {G : ℂ → Mat 3} {δ : ArithmeticDerivation}

theorem col_conjugate {M E : Mat 3} (hM : M.det ≠ 0) (a : ℂ) (j : Fin 3) :
    (M⁻¹ * E * M).mulVec (M⁻¹.col j) = a • M⁻¹.col j ↔ E.col j = a • Pi.single j 1 := by
  have hi : Injective M⁻¹.mulVec := by
    refine (show LeftInverse M.mulVec M⁻¹.mulVec from fun u => ?_).injective
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM),one_mulVec]
  rw [←hi.eq_iff (a:=E.col j) (b:=a • Pi.single j 1),mulVec_smul,mulVec_single_one]
  change (M⁻¹ * E * M * M⁻¹).col j = _ ↔ _
  rw [mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hM),mul_one]
  rfl

theorem Good.tangent_at (h : Good C j) {i : Space P} {x : ℂ} (hm : Active C i j x)
    (hG : Canonical C j δ G x) (hg : ∀ᶠ u in 𝓝 x, SolvesAt A (arithVel δ A) G u) :
    ∃ c : ℂ, δ x • deriv (ray C j i) x = δ ∘ ray C j i x +
      (discrepancy δ (C.C i) G x).mulVec (ray C j i x) + c • ray C j i x := by
  obtain ⟨B,hB,he⟩ := horizontal_correction h.weight h.shape h.moving h.index h.arithmetic h.regular h.sites h.adapted δ
  let k := AffineLine.of x hm.marked.1
  let v := highColumn j (C.C k) (coord k)
  have hv : v ∈ piece V.label (V.H k k) 1 := by
    simpa only [line_coord] using (column_in_top C k j h.adapted h.shape h.index).self_of_nhds.2
  obtain ⟨c,hc⟩ := scalar_betti C k B G v (he _ hm.marked.1 _ hG hg)
    (horizontal_ray C hB h.weight (h.full k) h.shape (highColumn_ne C k j) hv)
  have hh : (G x).col j = c • Pi.single j 1 := (col_conjugate (C.det k) c j).mp hc
  have hj := (col_conjugate hm.det c j).mpr hh
  refine ⟨c,?_⟩
  have hu := velocity_high j hm.linear.differentiableAt hm.det G δ
  exact hu.trans (congrArg (fun u => δ ∘ ray C j i x + (discrepancy δ (C.C i) G x).mulVec (ray C j i x) + u) hj)

end
end ZilberPink.Fuchsian.SpinSquare.PointField
