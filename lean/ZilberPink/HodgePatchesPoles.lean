import ZilberPink.HodgeExceptionPacket

/-!
# Deleted sets read from a tuple of parameters with possible repeated entries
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

open BoundaryFamily RealizedFamily
variable {W : Slots d l → Ring h} {Q B : FamilyMatrix h r} {N : Mat r}
    {V : Variation (AffineLine.model P) r} {S : Set (Path x x)} {t : Vec n}

namespace Exceptional

variable {y : Vec (h+r*r)} {z : ℂ}

def deleted (s : Fin l → Fin q) (u : Vec q) := Finset.univ.image (u ∘ s)

theorem algebraic_deleted (s : Fin l → Fin q) {u : Vec q} (hu : ∀ i, IsAlgebraic ℚ (u i)) :
    ∀ p ∈ deleted s u, IsAlgebraic ℚ p := by
  intro p hp
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hp
  exact hu _

theorem read_numbering (s : Fin l → Fin q) (u : Vec q) (he : deleted s u = P) :
    ∃ t : Fin P.card → Fin q, u ∘ t = numbered P := by
  have h (i : Fin P.card) : ∃ j, u j = numbered P i := by
    have hi : numbered P i ∈ deleted s u := he.symm ▸ (numbering P i).property
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hi
    exact ⟨s j,hj⟩
  choose t ht using h
  exact ⟨t,funext ht⟩

theorem specialize_deleted {k l : ℕ} {s : Fin l → Fin q} {t : Fin k → Fin q} {u y : Vec q}
    (he : deleted s u = deleted t u) (hy : y ∈ parameterClosure u) : deleted s y = deleted t y := by
  have hj (i j : Fin q) (h : u i = u j) : y i = y j := by
    have hh := (mem_parameterClosure.mp hy) (MvPolynomial.X i - MvPolynomial.X j)
    simp only [MvPolynomial.eval₂_sub,MvPolynomial.eval₂_X,sub_eq_zero] at hh
    exact hh h
  have hi {k l : ℕ} (s : Fin l → Fin q) (t : Fin k → Fin q) (h : deleted s u = deleted t u) :
      deleted s y ⊆ deleted t y := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    have he : u (s i) ∈ deleted t u := by rw [← h];exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
    obtain ⟨j,_,he⟩ := Finset.mem_image.mp he
    exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,hj _ _ he⟩
  exact Finset.Subset.antisymm (hi s t he) (hi t s he.symm)

end Exceptional

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
