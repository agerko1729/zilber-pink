import ZilberPink.AXField
import ZilberPink.AXMonodromy
import ZilberPink.AJSeparated
import ZilberPink.MLCoefficients

/-!
# Multiplicity freeness in a dense realization of the loops

Commutativity of the matrix commutant transfers between
characteristic-zero fields. Enlarging the matrix image
preserves commutativity of the commutant. Density supplies
semisimplicity by trace separation.
-/

namespace ZilberPink.Coordinates.Variation

open Arithmetic Set

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {G K : Type*} [Group G]

theorem commutativeCommutant_field [Field K] [CharZero K] (z : X)
    (h : ∀ A B : Mat r,
      (∀ γ : Path (M.point z) (M.point z), Commute A (V.transportChange γ).l) →
      (∀ γ : Path (M.point z) (M.point z), Commute B (V.transportChange γ).l) → Commute A B)
    (σ : G →* Square K r) (R : V.monodromyGroup z → Square ℤ r)
    (hR : ∀ j, (R j).map (Int.castRingHom ℂ) = j.val.l)
    (hl : range (fun j => (R j).map (Int.castRingHom K)) ⊆ range σ) :
    CommutativeCommutant σ := by
  have hc : CommutativeCommutant (fun j => (R j).map (Int.castRingHom ℂ)) := by
    intro A B ha hb
    simp only [hR] at ha hb
    exact h A B (fun γ => ha ⟨_, γ, rfl⟩) (fun γ => hb ⟨_, γ, rfl⟩)
  intro A B ha hb
  have he (T : Square K r) (ht : ∀ g, Commute T (σ g)) (j : V.monodromyGroup z) :
      Commute T ((R j).map (Int.castRingHom K)) := by
    obtain ⟨g, hg⟩ := hl (mem_range_self j)
    exact hg ▸ ht g
  exact CommutativeCommutant.change_field_int R hc A B (he A ha) (he B hb)

theorem multiplicityFree_dense [IrreducibleSpace X] [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    (hs : M.Smooth) (z : X)
    (h : ∀ A B : Mat r,
      (∀ γ : Path (M.point z) (M.point z), Commute A (V.transportChange γ).l) →
      (∀ γ : Path (M.point z) (M.point z), Commute B (V.transportChange γ).l) → Commute A B)
    (σ : G →* Square K r) (R : V.monodromyGroup z → Square ℤ r)
    (hR : ∀ j, (R j).map (Int.castRingHom ℂ) = j.val.l)
    (hl : range (fun j => (R j).map (Int.castRingHom K)) ⊆ range σ)
    (hu : range σ ⊆ closure (range fun j => (R j).map (Int.castRingHom K))) :
    MultiplicityFree (matrixRep σ) := by
  haveI := ((V.integral_monodromy_trace_field hs z K R hR).of_dense hl hu).semisimple
  exact matrix_multiplicityFree_of_commutant σ (V.commutativeCommutant_field z h σ R hR hl)

end ZilberPink.Coordinates.Variation
