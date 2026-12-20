import ZilberPink.FrameSpecialization

/-!
# Restoring a continuously varying marking inside the original chart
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

variable {a : Vec n} {T : Vec n → Mat r}

theorem changeMark_tendsto (ha : Good C a) (ht : ContinuousAt T a) (he : T a = 1) :
    Tendsto (fun t => changeMark (T t) (C.g t)) (𝓝 a) (𝓝 (C.g a)) := by
  let F := fun t => changeMark (T t) (C.g t)
  have h₀ : F a = C.g a := by simp only [F,he,changeMark,mul_one,pack_base_matrix]
  have hM : ContinuousAt (fun t => FrameTuple.matrix h r (C.g t) * T t) a :=
    ((continuous_mark _ _).continuousAt.comp ha.1).mul ht
  have hF : ContinuousAt F a := by
    apply continuousAt_pi.mpr
    intro i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp only [F,changeMark,pack,Fin.append_left,base]
      exact (continuous_apply _).continuousAt.comp ha.1
    simp only [F,changeMark,pack,Fin.append_right]
    exact (continuous_apply _).continuousAt.comp ((continuous_apply _).continuousAt.comp hM)
  exact h₀ ▸ hF.tendsto

theorem changeMark_lift (hI : Saturated (markingSlots h r) p) (ha : Good C a)
    (ht : ContinuousAt T a) (he : T a = 1) :
    ∃ L : Vec n → Vec n, Tendsto L (𝓝 a) (𝓝 a) ∧
      ∀ᶠ t in 𝓝 a, C.g (L t) = changeMark (T t) (C.g t) ∧ source C (L t) = source C t := by
  let F := fun t => changeMark (T t) (C.g t)
  have hF := changeMark_tendsto ha ht he
  have hd := (retract_continuous C).tendsto (C.g a)
  rw [ha.2.1] at hd
  refine ⟨retract C ∘ F,hd.comp hF,?_⟩
  filter_upwards [ha.2.2.1,hF.eventually ha.2.2.2] with t hp hh
  have hs : Same (markingSlots h r) (C.g t) (F t) := (same_iff_base _ _).mpr (preserves_base _ _).symm
  have hm := hI (C.g t) (F t) hp
  rw [hs.fill] at hm
  refine ⟨hh hm,?_⟩
  change base h r (C.g (retract C (changeMark (T t) (C.g t)))) = _
  rw [hh hm,preserves_base]
  rfl

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
