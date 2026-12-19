import ZilberPink.ConductorReturns
import ZilberPink.ProjectPacketUniform
import ZilberPink.ProjectPacketTurn
import ZilberPink.ProjectPacketWitness

/-!
# Returning to a moderate projection in either affine chart
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve

open Separation Coordinates Polynomial
noncomputable section
open scoped NumberField
open CycloSpecialization (atValue)

open Filter
open scoped Topology

variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec 1}

theorem exists_moderate_returns (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hi : IndependentResidue L u g x) (hk : g < κ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ a in (L : Filter ℕ), ∃ m : ℕ,
      ∀ (E : CoeffField) [NumberField E], Gaussian.field ≤ E → (Module.finrank ℚ E:ℝ) ≤ fineScale u ε a →
        ∀ (n : ℕ) (V : ℂ → Set (Vec n)), Witness E V → ∀ B : ℕ,
          ∃ (N : ℕ) (S : Finset ℂ), B ≤ N ∧ ConjugateSet E m N S ∧
            (∀ z ∈ S, ∀ t ∈ S, ∀ v ∈ V z, ∀ w ∈ V t, Related E z v t w) ∧
            ∀ z ∈ S, ‖z-x a 0‖ < fineRadius u κ a ∧
              ∃ h : ℕ, Locus.ArithmeticCost (fun _ : Fin 1 => z) (Module.finrank ℚ E*m*N) h ∧
                (Module.finrank ℚ E:ℝ)*m*(h+(u a:ℝ)^ε) ≤ (fineScale u κ a)^(1-ε) := by
  obtain ⟨ε,hε,h⟩ := uniform_turn hu hm hi hk
  refine ⟨ε,hε,?_⟩
  filter_upwards [h] with a h
  obtain ⟨m,D,hD,hL,ht,hd,hcost⟩ := h
  refine ⟨m+2,fun E hE hg hdeg n V hV B => ?_⟩
  letI := hE
  let t := x a 0
  obtain ⟨P⟩ := (hV.turned t).presentation
  obtain ⟨U,hU,he⟩ := P.exists_equations
  obtain ⟨N,S,hN,hS,h⟩ := hd.simultaneous hD hg U hU (max B (avoidBound P.F))
  have hr (z : ℂ) (hz : z ∈ S) : z ≠ 0 ∧ ‖turn t z - t‖ < fineRadius u κ a := by
    simpa only [fineDepth,fineRadius,neg_mul] using turn_near hL ht (h z hz).1.le
  have ho := he hS ((le_max_right _ _).trans hN) (fun z hz f hf => ((h z hz).2.2 f hf).2)
  refine ⟨N,S.image (turn t),(le_max_left _ _).trans hN,hS.turn t,?_,?_⟩
  · intro a ha b hb v hv w hw
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨σ,hσ,hzy,he⟩ := ho z hz y hy v ⟨(hr _ hz).1,hv⟩ w ⟨(hr _ hy).1,hw⟩
    exact ⟨σ,hσ,by rw [turn_aut,hzy],he⟩
  intro a ha
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b,hb,hb'⟩ := (h z hz).2.1
  exact ⟨(hr z hz).2,b,turn_arithmeticCost hb t,hcost E b hdeg hb'⟩

end
end ZilberPink.Precision.LineApprox.LocalPacket.Cluster.Curve
