import ZilberPink.SplitCompletion
import ZilberPink.SplitConjugation

/-!
# Character orbits before and after completion

A continuous character on the completed fiber group has
finite orbit precisely when its restriction to ordinary
fiber elements has finite orbit under the ordinary group.
-/

namespace ZilberPink.Trace.SplitExact

open Set Function Arithmetic
noncomputable section

variable {N E B : Type} [Group N] [Group E] [Group B]
    {i : N →* E} {p : E →* B} {s : B →* E} (D : SplitExact i p s) (hf : Group.FG N)

theorem conjugation_eta (g : E) (a : N) :
    (D.completed hf).conjugation (eta E g) (eta N a) = eta N (D.conjugation g a) := by
  apply D.completed_injective hf
  rw [conjugation_val,completedMap_eta,completedMap_eta,D.conjugation_val,map_mul,map_mul,map_inv]

private theorem finite_range_iff {K L : Type} [TopologicalSpace L] [T2Space L]
    (V : Completion E → Completion N → L) (W : E → N → K)
    (hv : Continuous (fun x : Completion E × Completion N => V x.1 x.2)) {f : K → L} (hi : Injective f)
    (he : ∀ g a, V (eta E g) (eta N a) = f (W g a)) :
    (range V).Finite ↔ (range W).Finite := by
  have h₁ (a : Completion N) : Continuous (fun g : Completion E => (g,a)) :=
    continuous_id.prodMk continuous_const
  have h₂ (g : Completion E) : Continuous (fun a : Completion N => (g,a)) :=
    continuous_const.prodMk continuous_id
  have hV : Continuous V := continuous_pi fun a => hv.comp (h₁ a)
  have ht (g : Completion E) : Continuous (V g) := hv.comp (h₂ g)
  let R := fun u : Completion N → L => u ∘ eta N
  let P := fun u : N → K => f ∘ u
  have hj : Injective P := fun a b h => funext fun n => hi (congrFun h n)
  have hk : InjOn R (range (V ∘ eta E)) := by
    rintro _ ⟨g,rfl⟩ _ ⟨t,rfl⟩ h
    exact funext (completed_ext (ht (eta E g)) (ht (eta E t)) (congrFun h))
  have hm : R '' range (V ∘ eta E) = P '' range W := by
    rw [← range_comp,← range_comp]
    apply congrArg range
    funext g a
    exact he g a
  change (range V).Finite ↔ (range W).Finite
  constructor
  · intro h
    have hh : (R '' range (V ∘ eta E)).Finite := (h.subset (range_comp_subset_range _ _)).image R
    rw [hm] at hh
    exact hh.of_finite_image hj.injOn
  intro h
  have hh : (R '' range (V ∘ eta E)).Finite := hm.symm ▸ h.image P
  have ha := hh.of_finite_image hk
  refine ha.subset ?_
  rintro _ ⟨g,rfl⟩
  have hb : range (eta E) ⊆ V ⁻¹' range (V ∘ eta E) := by
    rintro _ ⟨a,rfl⟩
    exact mem_range_self a
  exact closure_minimal hb (ha.isClosed.preimage hV) (dense_eta E g)

theorem finite_orbit_iff {K L : Type} [TopologicalSpace L] [T2Space L]
    {χ : N → K} {ψ : Completion N → L} (hc : Continuous ψ) {f : K → L} (hi : Injective f)
    (he : ∀ a, ψ (eta N a) = f (χ a)) :
    (traceOrbit (D.completed hf).conjugation ψ).Finite ↔ (traceOrbit D.conjugation χ).Finite := by
  let S := D.completed hf
  let V := fun (g : Completion E) (a : Completion N) => ψ (S.conjugation g a)
  let W := fun (g : E) (a : N) => χ (D.conjugation g a)
  have hv := S.continuous_action (completedMap_continuous i)
  refine finite_range_iff V W (hc.comp hv) hi fun g a => ?_
  change ψ ((D.completed hf).conjugation (eta E g) (eta N a)) = f (χ (D.conjugation g a))
  rw [D.conjugation_eta hf,he]

end
end ZilberPink.Trace.SplitExact
