import ZilberPink.RectanglePackets

/-!
# Infinite trace orbit supplies packets on which the nested experiment cannot exist
-/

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
