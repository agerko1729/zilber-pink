import ZilberPink.ABWSaturation
import ZilberPink.ABGAction

/-!
# Annihilators of the orbit rows on a band and on the full lattice

Both annihilators are invariant under the group. The full
annihilator is saturated. Approximation on one band by
a stable subspace in the initial row kernel identifies
its saturation with the full annihilator.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]
variable {E Γ : Type} [AddCommGroup E] [Module R E] [Group Γ]

namespace Action

variable (A : Action Γ E)

def annihilator : Submodule R E := ⨅ g, (A.row g).ker

def bandKernel (m : ℕ) : Submodule R E := ⨅ g, (multiples R m).comap (A.row g)

theorem mem_annihilator {x : E} : x ∈ A.annihilator ↔ ∀ g, A.row g x = 0 :=
  Submodule.mem_iInf _

theorem mem_bandKernel {m : ℕ} {x : E} :
    x ∈ A.bandKernel m ↔ ∀ g, PadicInt.toZModPow m (A.row g x) = 0 := by
  rw [bandKernel,Submodule.mem_iInf]
  refine forall_congr' fun g => ?_
  rw [digit_eq_zero]
  change (∃ a, (2:R)^m * a = A.row g x) ↔ ∃ a, A.row g x = (2:R)^m * a
  exact exists_congr fun _ => eq_comm

theorem annihilator_le_bandKernel (m : ℕ) : A.annihilator ≤ A.bandKernel m := by
  intro x hx
  exact A.mem_bandKernel.mpr fun g => by rw [A.mem_annihilator.mp hx,map_zero]

theorem annihilator_saturated : saturation A.annihilator ≤ A.annihilator :=
  le_iInf fun g => saturation_le _ (iInf_le _ g) (saturation_ker (A.row g))

def Stable (D : Submodule R E) : Prop := ∀ g, ∀ x ∈ D, A.ρ g x ∈ D

theorem stable_annihilator : A.Stable A.annihilator := by
  intro g x hx
  apply A.mem_annihilator.mpr
  intro j
  have h := A.mem_annihilator.mp hx (j*g)
  rw [row_mul] at h
  exact h

theorem stable_bandKernel (m : ℕ) : A.Stable (A.bandKernel m) := by
  intro g x hx
  apply A.mem_bandKernel.mpr
  intro j
  have h := A.mem_bandKernel.mp hx (j*g)
  rw [row_mul] at h
  exact h

theorem stable_le_annihilator {D : Submodule R E} (hd : A.Stable (saturation D)) (he : D ≤ A.e.ker) :
    D ≤ A.annihilator :=
  fun _ hx => A.mem_annihilator.mpr fun g => saturation_le D he (saturation_ker A.e) (hd g _ (le_saturation D hx))

def Captures (m j : ℕ) (D : Submodule R E) : Prop :=
  ∀ x ∈ A.bandKernel m, (2:R)^j • x ∈ D ⊔ multiples E m

variable [Module.Finite R E]

theorem saturation_eq_annihilator {m j : ℕ} {D : Submodule R E} (hj : j < m) (hD : A.Captures m j D)
    (hs : A.Stable (saturation D)) (he : D ≤ A.e.ker) : saturation D = A.annihilator :=
  saturation_eq_of_congruent D A.annihilator_saturated (IsNoetherian.noetherian _)
    (A.stable_le_annihilator hs he) hj (fun x hx => hD x (A.annihilator_le_bandKernel m hx))

end Action

end
end ZilberPink.DyadicOrbit
