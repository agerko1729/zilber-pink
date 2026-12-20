import ZilberPink.FrameSpecialization

/-!
# Reconstructing chart points after changing from a Betti basis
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

open Specialization

def unmark (N : Mat r) (p : Vec (h+r*r)) := changeMark N⁻¹ p

theorem remark_unmark (p : Vec (h+r*r)) {N : Mat r} (hN : N.det ≠ 0) :
    changeMark N (unmark N p) = p := by
  rw [unmark,changeMark,changeMark,base_pack,matrix_pack,mul_assoc,
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hN),mul_one,pack_base_matrix]

theorem same_base_specializes (H : Saturated (markingSlots h r) p) {y z : Vec (h+r*r)}
    (hy : Specialization.Specializes p y) (he : base h r z = base h r y) :
    Specialization.Specializes p z := by
  have ht := H y z hy
  rwa [((same_iff_base _ _).mpr he.symm).fill] at ht

/-- The free-frame relation locus remains unchanged, even when
the new marking has additional arithmetic relations. -/
theorem unmark_recover (C : Specialization.Chart p n) (H : Saturated (markingSlots h r) p)
    {N : Mat r} (hN : N.det ≠ 0) :
    ∃ L : Vec (h+r*r) → Vec n, Tendsto L (𝓝 (unmark N p)) (𝓝 0) ∧
      ∀ᶠ y in 𝓝 (unmark N p), Specialization.Specializes (unmark N p) y →
        C.g (L y) = changeMark N y ∧ source C (L y) = base h r y := by
  let L := retract C ∘ changeMark N
  have ht := (changeMark_analytic N (unmark N p)).continuousAt.tendsto
  rw [remark_unmark p hN] at ht
  have hc := (retract_continuous C).tendsto p
  rw [show retract C p = 0 from sub_self _] at hc
  have hu : Specialization.Specializes p (unmark N p) :=
    same_base_specializes H (fun _ h => h) (preserves_base _ _)
  refine ⟨L,hc.comp ht,?_⟩
  filter_upwards [ht.eventually C.recover] with y hy hs
  have hp : Specialization.Specializes p (changeMark N y) :=
    same_base_specializes H (fun i hi => hs i (hu i hi)) (preserves_base _ _)
  have he : C.g (L y) = changeMark N y := hy hp
  exact ⟨he,(congrArg (base h r) he).trans (preserves_base _ _)⟩

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
