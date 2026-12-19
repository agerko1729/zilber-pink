import ZilberPink.ConductorReturns
import ZilberPink.PacketCurvePrime
import ZilberPink.PacketCurveEstimates

/-!
# Conjugate packets for affine covers of one projected coordinate

Each initial lift can be compared simultaneously
with all choices of one admissible lift above
each projected conjugate. The orbit bound can
be smaller than the product of coordinate degrees.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve

open Separation Coordinates Polynomial
noncomputable section
open scoped NumberField
open CycloSpecialization (atValue)

open Filter
open scoped Topology

variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ C : ℝ} {x : ℕ → Vec 1}

theorem exists_returns (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hi : IndependentResidue L u g x) (hk : g < κ)
    (hx : ∀ᶠ a in (L : Filter ℕ), ‖x a 0‖ ≤ C) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ᶠ a in (L : Filter ℕ), ∃ m : ℕ,
      ∀ (E : CoeffField) [NumberField E], Gaussian.field ≤ E → (Module.finrank ℚ E:ℝ) ≤ fineScale u δ a →
        ∀ (n : ℕ) (V : ℂ → Set (Vec n)) (P : Presentation E V) (B : ℕ),
          ∃ (N : ℕ) (S : Finset ℂ), B ≤ N ∧ ConjugateSet E m N S ∧
            (∀ z ∈ S, ∀ t ∈ S, ∀ v ∈ V z, ∀ w ∈ V t, Related E z v t w) ∧
            ∀ z ∈ S, ‖z-x a 0‖ < fineRadius u κ a ∧
              ∃ h : ℕ, Locus.ArithmeticCost (fun _ : Fin 1 => z) (Module.finrank ℚ E*m*N) h ∧
                (Module.finrank ℚ E:ℝ)*m*(h+(u a:ℝ)^ε) ≤ (fineScale u κ a)^(1-ε) ∧
                ∀ v ∈ V z, OrbitBound E z v (degreeBound P.F) ∧
                  ∀ b, OrbitBound E z v b → Bounds E z v S V b (h+(u a:ℝ)^ε) ((fineScale u κ a)^(1-ε)) := by
  obtain ⟨ε,δ,hε,hδ,h⟩ := exists_cyclotomic_returns hu hm hi hk hx
  refine ⟨ε,δ,hε,hδ,?_⟩
  filter_upwards [h] with a h
  obtain ⟨m,h⟩ := h
  refine ⟨m,fun E hE hg hE' n V P B => ?_⟩
  obtain ⟨U,hU,he⟩ := P.exists_equations
  obtain ⟨N,S,hN,hS,h⟩ := h E hg hE' U hU (max B (avoidBound P.F))
  have hN' := (le_max_right B _).trans hN
  have ht := he hS hN' (fun t ht f hf => by
    obtain ⟨h,_,_,he⟩ := (h t ht).2
    exact (he f hf).2.1)
  refine ⟨N,S,(le_max_left _ _).trans hN,hS,ht,fun z hz => ?_⟩
  obtain ⟨hr,h,hcost,hK,_⟩ := h z hz
  refine ⟨hr,h,hcost,hK,fun v hv => ⟨P.orbitBound hS hz hv hN',fun b hb => ?_⟩⟩
  exact bounds_of_orbit hS hz hb (fun t ht' => ht z hz t ht' v hv) (by positivity) hK

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve
