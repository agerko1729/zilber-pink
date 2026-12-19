import ZilberPink.RectangleExperiment
import ZilberPink.GaloisPacketWord

/-!
# One word and two packets over one initial field
-/

namespace ZilberPink.Trace.Markings

open Function Set Filter
open scoped Topology
noncomputable section

open Trace GaloisPacket
variable {W F H D T Γ : Type} [Group W] [Group F] [TopologicalSpace F] [Group Γ]
    [Fintype H] [Fintype D] [DecidableEq D] [Fintype T] (M : Markings W F H D T Γ)
    {E : SubfieldQ} (p : E.fixingSubgroup →* M.kernel) (x : M.State)
    (θ : ℝ) (l : Ultrafilter ℝ)

/-- Actual packet and discrepancy hypotheses at the scale k. -/
structure PairSequence where
  a : W
  mem : a ∈ tests M.u M.w
  g : ℝ → E.fixingSubgroup
  t : ℝ → ℕ
  K : ∀ k, M.PacketField p x (t k + width θ k)
  candidate : ∀ᶠ k in (l : Filter ℝ), M.Candidate (fun _ => p) x a (width θ) (width θ) k (g k) (t k)
  small : ∀ h ≥ (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ k in (l : Filter ℝ),
    ∀ (L : SubfieldQ) [FiniteDimensional ℚ L] (hL : (K k).K ≤ L),
      Disjoint (packet hL 1) (packet hL (g k).val) ∧
      mass (packet hL 1) = mass (packet hL (g k).val) ∧
      (1+h+Real.log k+(t k+width θ k : ℕ))/(mass (packet hL 1)*k) < ε

theorem exists_pairSequence [FiniteDimensional ℚ E]
    (hf : (M.kernel.subtype.comp p).range.FiniteIndex)
    (ha : ∀ a : W, Continuous (fun g => M.α (p g : Γ) (M.ι a)))
    (hd : (gram (M.ordinary x) M.w M.b).det ≠ 0)
    (hi : ¬ (range (fun g : Γ => coefficient x.full M.e ∘ M.α g⁻¹)).Finite)
    (hθ : 0 < θ) (he : 2*((Fintype.card H * Fintype.card D^2 + Fintype.card D : ℕ):ℝ)*θ < 1)
    (hl : (l : Filter ℝ) ≤ atTop) : Nonempty (M.PairSequence p x θ l) := by
  obtain ⟨a,hm,g,t,K,hc,hs⟩ := M.packets_one_word p x hf ha hd hi hθ he l id (tendsto_id.mono_left hl)
  exact ⟨⟨a,hm,g,t,K,hc,hs⟩⟩

end
end ZilberPink.Trace.Markings
