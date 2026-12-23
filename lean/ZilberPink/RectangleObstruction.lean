import ZilberPink.RectangleExperiment
import ZilberPink.GaloisPacketWord

/-!
# Infinite trace orbit supplies packets on which the nested experiment cannot exist
-/

/-!
## One word and two packets over one initial field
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

/-! ## Obstruction from the trace orbit -/

namespace ZilberPink.Trace.Markings

open Function Set Filter
open scoped Topology
noncomputable section

open Trace Entropy GaloisPacket
variable {W F H D T Γ : Type} [Group W] [Group F] [TopologicalSpace F] [Group Γ]
    [Fintype H] [Fintype D] [DecidableEq D] [Fintype T] (M : Markings W F H D T Γ)
    {E : SubfieldQ} (p : E.fixingSubgroup →* M.kernel) (x : M.State)
    (θ : ℝ) (l : Ultrafilter ℝ)

variable {M p x θ l} (A : M.PairSequence p x θ l)

def PairSequence.entropy (k : ℝ) :=
  gateEntropy (markedGate (M.ordinary (p (A.g k) • x)) A.a (A.t k) (width θ k))

theorem PairSequence.no_bounds (hl : (l : Filter ℝ) ≤ atTop) (hθ : 0 < θ)
    (hint : ∃ c : ℤ, coefficient (M.ordinary x) M.e A.a = c) :
    ¬ RectangleBounds l Real.log (width θ) A.entropy := by
  obtain ⟨c,hc⟩ := hint
  let δ := θ / (2 * Real.log 2)
  have hδ : 0 < δ := by unfold δ; positivity
  rintro ⟨N,P,Q,C,hN,hv,hP,hQ,hp,hq,h₁,h₂⟩
  have hr := Real.tendsto_log_atTop.mono_left hl
  have ht := vanishing_ratio_of_volumeTests (Y := fun k => M.ordinary (p (A.g k) • x))
    (s := width θ) (t := A.t) hc (A.candidate.mono fun _ hi => ⟨hi.1,hi.2.1,hi.2.2.2.1,hi.2.2.2.2.1⟩)
    hr hN hv hP hQ hp hq C h₁ h₂
  obtain ⟨k,hk,hr',h'⟩ := (((width_large hθ).filter_mono hl).and
    ((hr.eventually (eventually_gt_atTop 0)).and (ht.eventually (gt_mem_nhds hδ)))).exists
  exact (not_lt_of_ge hk.2) ((div_lt_iff₀ hr').mp h')

theorem PairSequence.no_experiment (hl : (l : Filter ℝ) ≤ atTop) (hθ : 0 < θ)
    (hint : ∃ c : ℤ, coefficient (M.ordinary x) M.e A.a = c) :
    ¬ Nonempty (Rectangle.Experiment l Real.log (width θ) A.entropy) :=
  fun ⟨e⟩ => A.no_bounds hl hθ hint e.bounds

end
end ZilberPink.Trace.Markings
