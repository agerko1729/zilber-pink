import Mathlib.Topology.Connected.PathConnected
import ZilberPink.CharacterInvariant

/-!
# Invariant classes propagate on the covering
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

namespace Sheets
variable {B : Type*} [TopologicalSpace B] {L : B → Type*} (D : Sheets B L)

variable {S : ∀ x, Set (L x)}

theorem Invariant.clopen (h : D.Invariant S) : IsClopen {u : D.Total | u.label ∈ S u.proj} := by
  constructor
  · rw [← isOpen_compl_iff]
    exact fun u hu => .of_forall fun y hy he => hu ((h _ y hy _).mpr he)
  exact fun u hu => .of_forall fun y hy => (h _ y hy _).mp hu

theorem Invariant.propagate (h : D.Invariant S) (u v : D.Total) (hu : u.label ∈ S u.proj)
    (hc : Joined u v) : v.label ∈ S v.proj := by
  obtain ⟨γ⟩ := hc
  have he := (h.clopen D).preimage γ.continuous
  have hx : (0:unitInterval) ∈ γ ⁻¹' {w : D.Total | w.label ∈ S w.proj} := by
    change (γ 0).label ∈ S (γ 0).proj
    rwa [γ.source]
  have ht := he.eq_univ ⟨_,hx⟩
  have hv : (1:unitInterval) ∈ γ ⁻¹' {w : D.Total | w.label ∈ S w.proj} := ht.symm ▸ mem_univ _
  change (γ 1).label ∈ S (γ 1).proj at hv
  rwa [γ.target] at hv

variable {L' : B → Type*} (E : Sheets B L') (f : ∀ x, L x → L' x)

def lift (v : D.Total) : E.Total := ⟨v.proj,f _ v.label⟩

theorem continuous_lift (h : ∀ x y (hd : y ∈ D.patch x) (he : y ∈ E.patch x) a,
    f y (D.tr x y hd a) = E.tr x y he (f x a)) : Continuous (D.lift E f) := by
  refine continuous_def.mpr fun U hU v hv => ?_
  have hh := hU (D.lift E f v) hv
  filter_upwards [hh,(E.opened _).eventually_mem (E.mem v.proj)] with y hy he hd
  change (⟨y,f y (D.tr v.proj y hd v.label)⟩ : E.Total) ∈ U
  rw [h v.proj y hd he]
  exact hy he

end Sheets

end
end ZilberPink.Energy.Characters
