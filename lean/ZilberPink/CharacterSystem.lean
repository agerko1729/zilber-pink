import ZilberPink.CharacterNarrow
import ZilberPink.CharacterPositive
import ZilberPink.CharacterPropagation

/-!
# Energy on the covering of reachable integral characters
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Cut Hermitian

variable {B : Type*} [TopologicalSpace B] {q : ℕ} (D : Family B q)

variable {A : Type*} [LocPathConnectedSpace B]

def Family.system (b : (D.sheets A).Total) : Sheets B (fun y => (D.sheets A).reached b y) :=
  (D.sheets A).narrow.restrict ((D.sheets A).reached_invariant b)

def Family.start (b : (D.sheets A).Total) : (D.system b).Total :=
  ⟨b.proj,b.label,Joined.refl b⟩

theorem Family.agreement (b : (D.sheets A).Total) (u : (D.system b).Total) :
    ∀ᶠ v in 𝓝 u, ∃ h : v.proj ∈ (D.chart u.proj).patch,
      v.label.val = transfer ((D.chart u.proj).e v.proj h).loops u.label.val := by
  filter_upwards [(D.system b).eventually_point u] with v hv
  obtain ⟨k,he⟩ := hv
  refine ⟨JoinedIn.target_mem k,?_⟩
  cases v with
  | mk x a =>
    have hh := eq_of_heq (Sheets.Total.mk.inj he).2
    exact congrArg Subtype.val hh

variable (b : (D.sheets ℤ).Total) (r : ℕ)

def Family.energy (u : (D.system b).Total) : ℝ := value (D.X u.proj) r u.label.val

variable (hb : Positive (D.X b.proj) r b.label)
include hb

theorem Family.positive (u : (D.system b).Total) : Positive (D.X u.proj) r u.label.val :=
  (D.positive_invariant r).propagate _ b ⟨u.proj,u.label.val⟩ hb u.label.property

theorem Family.energy_pos (u : (D.system b).Total) : 0 < D.energy b r u :=
  (D.positive b r hb u).pos

theorem Family.energy_germ (u : (D.system b).Total) (ρ : (D.X u.proj).G →* Mat r)
    (hρ : Realizes u.label.val ρ) :
    ∀ᶠ v in 𝓝 u, ∃ h : v.proj ∈ (D.chart u.proj).patch,
      D.energy b r v = wholeEnergy (moveCover (D.X u.proj).cover ((D.chart u.proj).e v.proj h).map) ρ := by
  filter_upwards [D.agreement b u] with v hv
  obtain ⟨h,he⟩ := hv
  refine ⟨h,?_⟩
  let E := (D.chart u.proj).e v.proj h
  rw [E.wholeEnergy_moveCover]
  exact (D.positive b r hb v).energy_eq (he.symm ▸ hρ.transport E.loops)

end
end ZilberPink.Energy.Characters
