import ZilberPink.LocalPacketReturns
import ZilberPink.RamifiedPackets
import ZilberPink.RamifiedPowers

/-!
# Uniform fine returns for totally ramified plane covers

For any admissible field and prime, a single
projected point works simultaneously for every
cover satisfying the local reduction hypotheses.
-/

namespace ZilberPink.Precision.LineApprox.LocalPacket.Plane

open Polynomial
noncomputable section
open scoped NumberField

open Separation
open Filter Coordinates
open scoped Topology

variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ C : ℝ} {x : ℕ → Vec 1}

theorem exists_plane_returns (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hi : IndependentResidue L u g x) (hk : g < κ)
    (hx : ∀ᶠ a in (L : Filter ℕ), ‖x a 0‖ ≤ C) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ᶠ a in (L : Filter ℕ), ∀ (E : CoeffField) [NumberField E],
      Gaussian.field ≤ E → (Module.finrank ℚ E:ℝ) ≤ fineScale u δ a → Generated E (fineScale u δ a) →
        ∀ (P : Ideal (𝓞 E)), P.IsPrime → ∀ k : ℕ, 0 < k → (k:ℝ) ≤ Real.exp (fineScale u δ a) →
          (k:𝓞 E) ∈ P → ∃ (z : ℂ) (m h : ℕ) (H : ℝ), 2 ≤ m ∧ Source P k m z H ∧
            ‖x a 0-z‖ < fineRadius u κ a ∧ Locus.ArithmeticCost (fun _ : Fin 1 => z) (Module.finrank ℚ E*m) h ∧
            (Module.finrank ℚ E:ℝ)*m*(h+(u a:ℝ)^ε) ≤ (fineScale u κ a)^(1-ε) ∧
            ∀ (F : Polynomial (Polynomial (𝓞 E))) (n : ℕ), Ramification P F n →
              PacketBound E z (h+(u a:ℝ)^ε) ((fineScale u κ a)^(1-ε)) (fiber (base E) F z) := by
  obtain ⟨ε,δ,hε,hδ,h⟩ := LocalPacket.exists_simultaneous_returns hu hm hi hk hx
  refine ⟨ε,δ,hε,hδ,?_⟩
  filter_upwards [h] with a h E hE hG hr hgen P hP k hk hk' hmemp
  obtain ⟨z,m,q,H,hd,hS,hz,hJ,hK,_⟩ := h E hG hr hgen P hP k hk hk' hmemp
  exact ⟨z,m,q,H,hd,hS,hz,hJ,hK,fun _ _ h => h.packet hS hP hmemp hd hk hG (by positivity) hK⟩

end
end ZilberPink.Precision.LineApprox.LocalPacket.Plane
