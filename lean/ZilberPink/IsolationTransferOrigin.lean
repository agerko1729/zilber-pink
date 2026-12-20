import ZilberPink.IsolationTransferGauge

/-!
# Choosing a common horizontal comparison at the initial integral frame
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

open GaugeFamily
namespace IsolationTransfer
variable {f : Fin r → ℤ} {i k m : ℕ} {D : Finset ℂ}

theorem comparison (R : Realization V A) {B : ℂ → Mat r} (U : Realization V B)
    (hA : LogarithmicEnds P A) (hB : LogarithmicEnds P B) {X Y : PolMat r}
    (ha : Clears P 1 X A) (hb : Clears P 1 Y B) (x : punctured P) :
    ∃ (e : ℕ) (T : PolMat r), Horizontal P A B (overPoles P e T) ∧
      (overPoles P e T x.val).det ≠ 0 ∧ overPoles P e T x.val * ConjugateReturn.initial x R = ConjugateReturn.initial x U := by
  obtain ⟨S,_,hS⟩ := exists_generating_loops P x
  have h₁ := ConjugateReturn.initial_det x R
  have h₂ := ConjugateReturn.initial_det x U
  obtain ⟨G,hG,h₀,hd,⟨e,T,he⟩,_⟩ := (hS.return_eq_iff_regular
    (fun _ hu => R.analytic_connection hu) (fun _ hu => U.analytic_connection hu) hA hB h₁ h₂).mp
    (fun γ _ => (R.returnMatrix_eq_betti γ).trans (U.returnMatrix_eq_betti γ).symm)
  have ht := of_entries he
  refine ⟨e,T,(gauge_iff ha hb (clears_overPoles P e T)).mpr ((gauge_iff ha hb ht).mp hG),?_⟩
  rw [← ht.eq x.property]
  exact ⟨hd _ x.property,by rw [h₀,mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h₁),mul_one]⟩

theorem enlarge_pair {a b : ℕ} (p : Vec a) (q : Vec b) (T : PolMat r) :
    ∃ (k : ℕ) (z : Vec k) (π : Fin a → Fin k) (σ : Fin b → Fin k) (U : FamilyMatrix k r),
      z ∘ π = p ∧ z ∘ σ = q ∧ atBase U z = T := by
  obtain ⟨k,z,s,U,_,he,hu,_⟩ := enlarge_aux (Fin.append p q) T T
  refine ⟨k,z,s ∘ Fin.castAdd b,s ∘ Fin.natAdd a,U,?_,?_,hu⟩
  · rw [← Function.comp_assoc,he];exact funext fun i => Fin.append_left _ _ i
  rw [← Function.comp_assoc,he];exact funext fun i => Fin.append_right _ _ i

theorem transfer_sites {a b : Vec k} {π : Fin l → Fin k} {σ : Fin i → Fin k}
    (h : Finset.univ.image (a ∘ π) = Finset.univ.image (a ∘ σ)) (ht : Specialization.Specializes a b) :
    Finset.univ.image (b ∘ π) = Finset.univ.image (b ∘ σ) := by
  have H {l i : ℕ} (π : Fin l → Fin k) (σ : Fin i → Fin k)
      (he : Finset.univ.image (a ∘ π) ⊆ Finset.univ.image (a ∘ σ)) :
      Finset.univ.image (b ∘ π) ⊆ Finset.univ.image (b ∘ σ) := by
    rintro _ hu
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨f,hf,hj⟩ := Finset.mem_image.mp (he (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
    exact Finset.mem_image.mpr ⟨f,hf,LowerDimension.specializes_equal ht hj⟩
  exact le_antisymm (H _ _ h.le) (H _ _ h.ge)

end IsolationTransfer

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
