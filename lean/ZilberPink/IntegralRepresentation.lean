import ZilberPink.TransportForm
import ZilberPink.ATTest
import Mathlib.Algebra.Module.Lattice

/-!
# One integral marking for a rational representation

A full finitely generated invariant lattice suffices.
The resulting integral matrices describe all group
elements in the same rational change of coordinates.
-/

namespace ZilberPink.Coordinates

open Arithmetic
noncomputable section

variable {G : Type} [Group G] {r : ℕ} (ρ : G →* Square ℚ r)

structure IntegralRepresentation where
  e : RationalChange r
  σ : G →* Square ℤ r
  compares : ∀ g, (σ g).map (Int.castRingHom ℂ) = e.act ((ρ g).map (algebraMap ℚ ℂ))

theorem exists_integralRepresentation (L : Submodule ℤ (Fin r → ℚ)) (hf : L.FG)
    (hs : Submodule.span ℚ (L : Set (Fin r → ℚ)) = ⊤) (hl : ∀ g x, x ∈ L → (ρ g).mulVec x ∈ L) :
    Nonempty (IntegralRepresentation ρ) := by
  classical
  haveI : Submodule.IsLattice ℚ L := ⟨hf,hs⟩
  have hd : Module.finrank ℤ L = r := by simpa using Submodule.IsLattice.finrank_of_pi ℚ L
  let b := Module.finBasisOfFinrankEq ℤ L hd
  let D : Square ℚ r := fun i j => (b j).val i
  have he : D.col = b.extendOfIsLattice ℚ := by
    funext j
    rw [Module.Basis.extendOfIsLattice_apply]
    rfl
  have hu : IsUnit D.det := (Matrix.isUnit_iff_isUnit_det D).mp
    (Matrix.linearIndependent_cols_iff_isUnit.mp (he.symm ▸ (b.extendOfIsLattice ℚ).linearIndependent))
  let e : RationalChange r :=
    { l := D⁻¹.map (algebraMap ℚ ℂ)
      v := D.map (algebraMap ℚ ℂ)
      lv := by rw [← Matrix.map_mul,Matrix.nonsing_inv_mul D hu]; simp
      vl := by rw [← Matrix.map_mul,Matrix.mul_nonsing_inv D hu]; simp
      l_rat := fun i j => ⟨D⁻¹ i j,rfl⟩
      v_rat := fun i j => ⟨D i j,rfl⟩ }
  let x (g : G) (j : Fin r) : L := ⟨(ρ g).mulVec (b j).val,hl _ _ (b j).property⟩
  let T (g : G) : Square ℤ r := fun i j => b.repr (x g j) i
  have h (g : G) : ρ g * D = D * (T g).map (Int.castRingHom ℚ) := by
    ext i j
    change (x g j).val i = ∑ k, (b k).val i * (b.repr (x g j) k : ℚ)
    have hh := congrArg (fun v : L => v.val i) (b.sum_repr (x g j)).symm
    simp only [Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply] at hh
    simpa only [zsmul_eq_mul,mul_comm] using hh
  have ht (g : G) : (T g).map (Int.castRingHom ℂ) = e.act ((ρ g).map (algebraMap ℚ ℂ)) := by
    change _ = D⁻¹.map (algebraMap ℚ ℂ) * (ρ g).map (algebraMap ℚ ℂ) * D.map (algebraMap ℚ ℂ)
    rw [← Matrix.map_mul,← Matrix.map_mul,mul_assoc,h,Matrix.nonsing_inv_mul_cancel_left D _ hu]
    ext i j
    exact (map_intCast (algebraMap ℚ ℂ) _).symm
  refine ⟨⟨e,{ toFun := T, map_one' := ?_, map_mul' := ?_ },ht⟩⟩
  · apply Matrix.map_injective (f := Int.castRingHom ℂ) Int.cast_injective
    dsimp only
    rw [ht]
    simp
  intro a b
  apply Matrix.map_injective (f := Int.castRingHom ℂ) Int.cast_injective
  simp only [ht,Matrix.map_mul,map_mul,e.act_mul]

end
end ZilberPink.Coordinates
