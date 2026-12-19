import ZilberPink.CharacterSystem
import ZilberPink.MotionGradient

/-!
# Energy in a fixed local marking on the character covering
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Cut Hermitian Motion

variable {B : Type*} [TopologicalSpace B] {q : ℕ} (D : Family B q)

variable [LocPathConnectedSpace B] (b : (D.sheets ℤ).Total)
    (A : PlaneAtlas (D.system b).Total)

namespace Family

def homeo (u : (D.system b).Total) (t : ℂ) : ℂ ≃ₜ ℂ := by
  classical
  let C := D.chart u.proj
  let y := ((A.chart u).lift t).proj
  exact if h : y ∈ C.patch then (C.e y h).map else Homeomorph.refl ℂ

def reference (u : (D.system b).Total) (t : ℂ) : FlatCover (D.X u.proj).G (PathCover.Total (D.X u.proj).w) := by
  classical
  let X := (D.X u.proj).cover
  exact if t = A.proj u then X else moveCover X (D.homeo b A u t)

theorem reference_center (u : (D.system b).Total) :
    D.reference b A u (A.proj u) = (D.X u.proj).cover := by simp [reference]

theorem chart_lift (u : (D.system b).Total) : Tendsto (A.chart u).lift (𝓝 (A.proj u)) (𝓝 u) := by
  have h := (A.chart u).cont.tendsto (A.proj u)
  rwa [(A.chart u).recover (A.mem u)] at h

theorem local_energy {r : ℕ} (hb : Positive (D.X b.proj) r b.label)
    (u : (D.system b).Total) (ρ : (D.X u.proj).G →* Mat r) (hρ : Realizes u.label.val ρ) :
    D.energy b r ∘ (A.chart u).lift =ᶠ[𝓝 (A.proj u)] fun t => wholeEnergy (D.reference b A u t) ρ := by
  filter_upwards [(D.chart_lift b A u).eventually (D.energy_germ b r hb u ρ hρ)] with t ht
  by_cases he : t = A.proj u
  · subst t
    rw [comp_apply,(A.chart u).recover (A.mem u),D.reference_center]
    exact (D.positive b r hb u).energy_eq hρ
  obtain ⟨k,hk⟩ := ht
  simpa only [comp_apply,reference,if_neg he,homeo,dif_pos k] using hk

end Family

end
end ZilberPink.Energy.Characters
