import ZilberPink.CharacterAction
import ZilberPink.CharacterTraceRing
import ZilberPink.SplitTraceOrbit

/-!
# Comparison with conjugation by the entire total fundamental group
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Arithmetic
namespace Conjugation
variable {N E B K : Type} [Group N] [Group E] [Group B]
    {i : N →* E} {p : E →* B} {s : B →* E} (D : Trace.SplitExact i p s)
    (χ : N → K) (h : ∀ a b, χ (a*b*a⁻¹) = χ b)

include h in
theorem section_trace (g : E) (u : N) : χ (D.conjugation g u) = χ (D.conjugation (s (p g)) u) := by
  have ht : g*(s (p g))⁻¹ ∈ p.ker := by
    change p (g*(s (p g))⁻¹) = 1
    rw [map_mul,map_inv,D.split,mul_inv_cancel]
  obtain ⟨a,ha⟩ := D.exact_range.ge ht
  have he : D.conjugation g u = a * D.conjugation (s (p g)) u * a⁻¹ := by
    apply D.faithful
    rw [D.conjugation_val,map_mul,map_mul,map_inv,D.conjugation_val,ha]
    group
  rw [he,h]

include h in
theorem section_orbit : traceOrbit D.conjugation χ = traceOrbit (D.conjugation.comp s) χ := by
  ext f
  constructor
  · rintro ⟨g,rfl⟩
    exact ⟨p g,funext fun u => (section_trace D χ h g u).symm⟩
  rintro ⟨g,rfl⟩
  exact ⟨s g,rfl⟩

end Conjugation

variable {K : Type} [CommRing K] {X : Plane} {r : ℕ} {χ : X.G → K}

theorem TraceOver.invariant (h : TraceOver X r χ) (a b : X.G) : χ (a*b*a⁻¹) = χ b := by
  obtain ⟨σ,hs⟩ := h
  rw [← hs,← hs,map_mul,map_mul,Matrix.trace_mul_comm,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]

theorem Plane.fg (hn : X.P.Nonempty) : Group.FG X.G := by
  obtain ⟨_,W⟩ := PathCover.punctured_scale X.P X.w hn
  obtain ⟨_,hA⟩ := W.axis
  obtain ⟨S,hS⟩ := hA.generators W.base W.deck
  exact Group.fg_iff.mpr ⟨S,hS.generates,hS.finite⟩

variable {B : Type} [TopologicalSpace B] {q : ℕ} (D : Family B q)
    (x : B) {t : (D.X x).G → K}

theorem Family.reached_total (h : TraceOver (D.X x) r t) :
    (D.sheets K).reached ⟨x,t⟩ x = traceOrbit (D.splitExact x).conjugation t :=
  (D.reached_action x t).trans (Conjugation.section_orbit (D.splitExact x) t h.invariant).symm

theorem Family.completed_finite_iff (h : TraceOver (D.X x) r t) (hn : (D.X x).P.Nonempty)
    {L : Type} [TopologicalSpace L] [T2Space L] {ψ : Trace.Completion (D.X x).G → L}
    (hc : Continuous ψ) {f : K → L} (hi : Injective f)
    (he : ∀ a, ψ (Trace.eta (D.X x).G a) = f (t a)) :
    (traceOrbit ((D.splitExact x).completed (Plane.fg hn)).conjugation ψ).Finite ↔
      ((D.sheets K).reached ⟨x,t⟩ x).Finite := by
  rw [D.reached_total x h]
  exact (D.splitExact x).finite_orbit_iff (Plane.fg hn) hc hi he

end
end ZilberPink.Energy.Characters
