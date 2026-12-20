import ZilberPink.FilteredPacketLeaves
import ZilberPink.GaugeFamilyOperator

/-!
# An arithmetic connection stays fixed under specialization of an enlarged tuple
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}

open FrameTuple FreeCoordinates
variable {h n q : ℕ} {p : Vec (h+r*r)} {C : Specialization.Chart p n}
    {w : Vec h → Space d l} {v : Vec h → Fin l → ℂ} {x : punctured P}

namespace Filtered

open ArithmeticKernel
local notation "k₀" => algebraicClosure ℚ ℂ
variable {a : Fin r → ℤ} {u : ℤ} {e : ℕ}

namespace GaugeFamily

variable {g k : ℕ} {s t : Vec k}

theorem fixed_value (ht : Specialization.Specializes s t) (F : Ring k)
    (h : IsAlgebraic ℚ (Specialization.value s F)) : Specialization.value t F = Specialization.value s F := by
  let z : k₀ := ⟨Specialization.value s F,mem_algebraicClosure_iff.mpr h⟩
  have he : ∀ u : Vec k, Specialization.value u (MvPolynomial.C z) = Specialization.value s F :=
    fun _ => MvPolynomial.eval₂_C ..
  exact ((show Specializes (Specialization.value s) (Specialization.value t) from ht).eq (he s).symm).trans (he t)

theorem fixed_poly (ht : Specialization.Specializes s t) (F : Polynomial (Ring k))
    (h : ∀ i, IsAlgebraic ℚ ((F.map (Specialization.value s)).coeff i)) :
    F.map (Specialization.value t) = F.map (Specialization.value s) := by
  ext i
  simp only [Polynomial.coeff_map] at h ⊢
  exact fixed_value ht _ (h i)

theorem fixed_matrix (ht : Specialization.Specializes s t) (F : FamilyMatrix k r)
    (h : ∀ i j a, IsAlgebraic ℚ ((atBase F s i j).coeff a)) : atBase F t = atBase F s :=
  Matrix.ext fun i j => fixed_poly ht (F i j) (h i j)

theorem algebraic_polePolynomial (hP : ∀ z ∈ P, IsAlgebraic ℚ z) (i : ℕ) :
    IsAlgebraic ℚ ((polePolynomial P).coeff i) := by
  let f := fun z : ℂ => if h : z ∈ P then (⟨z,mem_algebraicClosure_iff.mpr (hP z h)⟩ : k₀) else 0
  let D := ∏ z ∈ P, (Polynomial.X - Polynomial.C (f z))
  have hd : D.map (algebraMap k₀ ℂ) = polePolynomial P := by
    rw [show D = ∏ z ∈ P, (Polynomial.X - Polynomial.C (f z)) from rfl,Polynomial.map_prod,polePolynomial]
    apply Finset.prod_congr rfl
    intro z hz
    simp only [Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,f,dif_pos hz]
    rfl
  rw [← hd,Polynomial.coeff_map]
  exact mem_algebraicClosure_iff.mp (D.coeff i).property

theorem same_poles {P' : Finset ℂ} (he : polePolynomial P = polePolynomial P') : P = P' := by
  ext z
  apply not_iff_not.mp
  rw [← poles_ne_zero,← poles_ne_zero,← eval_polePolynomial,← eval_polePolynomial,he]

end GaugeFamily

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
