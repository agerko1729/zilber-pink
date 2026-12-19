import ZilberPink.CharacterTotalOrbit

/-!
# Counting trace sheets using profinite conjugation
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Arithmetic Trace

section
variable {N E K L : Type} [Group N] [Group E] [TopologicalSpace L] [T2Space L]

private theorem count_eq (V : Completion E → Completion N → L) (W : E → N → K)
    (hv : Continuous (fun x : Completion E × Completion N => V x.1 x.2)) {f : K → L} (hi : Injective f)
    (he : ∀ g a, V (eta E g) (eta N a) = f (W g a)) (ha : (range W).Finite) :
    (range V).ncard = (range W).ncard := by
  let R := fun u : Completion N → L => u ∘ eta N
  let P := fun u : N → K => f ∘ u
  have hj : Injective P := fun a b H => funext fun n => hi (congrFun H n)
  have hm (g : E) : R (V (eta E g)) = P (W g) := funext (he g)
  have h₁ (a : Completion N) : Continuous (fun g : Completion E => (g,a)) :=
    continuous_id.prodMk continuous_const
  have h₂ (g : Completion E) : Continuous (fun a : Completion N => (g,a)) :=
    continuous_const.prodMk continuous_id
  have hV : Continuous V := continuous_pi fun a => hv.comp (h₁ a)
  have ht (g : Completion E) : Continuous (V g) := hv.comp (h₂ g)
  have hr : Continuous R := continuous_pi fun a => continuous_apply _
  have hk : InjOn R (range V) := by
    rintro _ ⟨g,rfl⟩ _ ⟨j,rfl⟩ H
    exact funext (completed_ext (ht g) (ht j) (congrFun H))
  have hu : R '' range V = P '' range W := by
    apply Subset.antisymm
    · rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
      have hb : range (eta E) ⊆ (R ∘ V) ⁻¹' (P '' range W) := by
        rintro _ ⟨a,rfl⟩
        exact ⟨W a,mem_range_self a,(hm a).symm⟩
      exact closure_minimal hb ((ha.image P).isClosed.preimage (hr.comp hV)) (dense_eta E g)
    rintro _ ⟨_,⟨g,rfl⟩,rfl⟩
    exact ⟨V (eta E g),mem_range_self _,hm g⟩
  rw [← hk.ncard_image,hu,ncard_image_of_injective _ hj]

end

variable {B K L : Type} [TopologicalSpace B] [CommRing K] [TopologicalSpace L] [T2Space L]
    {q r : ℕ} (D : Family B q) (x : B) {t : (D.X x).G → K}

theorem Family.completed_count (h : TraceOver (D.X x) r t) (hn : (D.X x).P.Nonempty)
    {ψ : Completion (D.X x).G → L} (hc : Continuous ψ) {f : K → L} (hi : Injective f)
    (he : ∀ a, ψ (eta (D.X x).G a) = f (t a))
    (ha : ((D.sheets K).reached ⟨x,t⟩ x).Finite) :
    (traceOrbit ((D.splitExact x).completed (Plane.fg hn)).conjugation ψ).ncard =
      ((D.sheets K).reached ⟨x,t⟩ x).ncard := by
  rw [D.reached_total x h] at ha ⊢
  let S := D.splitExact x
  let C := S.completed (Plane.fg hn)
  refine count_eq (fun g a => ψ (C.conjugation g a)) (fun g a => t (S.conjugation g a))
    (hc.comp (C.continuous_action (completedMap_continuous _))) hi ?_ ha
  intro g a
  change ψ ((S.completed (Plane.fg hn)).conjugation (eta _ g) (eta _ a)) = f _
  rw [S.conjugation_eta (Plane.fg hn),he]

end
end ZilberPink.Energy.Characters
