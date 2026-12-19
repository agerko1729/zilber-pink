import ZilberPink.GaloisPacketCandidate
import ZilberPink.GaloisPacketPair

namespace ZilberPink.Trace.Markings

open RiemannCover GaloisPacket IntermediateField Set Function Module
open scoped Topology
noncomputable section

variable {W F H D T Γ : Type*} [Group W] [Group F] [TopologicalSpace F] [Group Γ]
    [Fintype D] [DecidableEq D] [Fintype T] (M : Markings W F H D T Γ)
    {E : SubfieldQ} (p : E.fixingSubgroup →* M.kernel) (x : M.State) (m : ℕ)

open Filter

theorem tendsto_width {θ : ℝ} (hθ : 0 < θ) : Tendsto (width θ) atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  let δ := θ / (2 * Real.log 2)
  have hδ : 0 < δ := by unfold δ; positivity
  filter_upwards [width_large hθ,Real.tendsto_log_atTop.eventually (eventually_ge_atTop ((n:ℝ)/δ))] with k hk h
  have hn : (n:ℝ) ≤ δ*Real.log k := by rwa [div_le_iff₀ hδ,mul_comm] at h
  exact_mod_cast hn.trans hk.2

variable [Fintype H] [FiniteDimensional ℚ E]

/-- The two packets when the first difference occurs inside a logarithmic band.
Their description by the two distinct reduced systems holds after any enlargement. -/
theorem log_packets_of_infinite
    (hf : (M.kernel.subtype.comp p).range.FiniteIndex)
    (ha : ∀ a : W, Continuous (fun g => M.α (p g : Γ) (M.ι a)))
    (hd : (gram (M.ordinary x) M.w M.b).det ≠ 0)
    (hinf : ¬ (range (fun g : Γ => coefficient x.full M.e ∘ M.α g⁻¹)).Finite)
    {θ h ε : ℝ} (hθ : 0 < θ) (he : 2 * ((Fintype.card H * Fintype.card D ^ 2 + Fintype.card D : ℕ) : ℝ)*θ < 1)
    (hh : 0 ≤ h) (hε : 0 < ε) :
    ∀ᶠ k : ℝ in atTop, ∃ a ∈ tests M.u M.w, ∃ (g : E.fixingSubgroup) (t : ℕ)
      (A : M.PacketField p x (t + width θ k)),
      M.Candidate (fun _ => p) x a (width θ) (width θ) k g t ∧
      ∀ (L : SubfieldQ) [FiniteDimensional ℚ L] (hL : A.K ≤ L),
        Disjoint (packet hL 1) (packet hL g.val) ∧
        mass (packet hL 1) = mass (packet hL g.val) ∧
        (1+h+Real.log k+(t+width θ k : ℕ))/(mass (packet hL 1)*k) < ε := by
  have ht := M.candidate_of_not_fixed_over_field p x hd (fun h => hinf (M.finite_of_packet_fixed p x hf h))
    (tendsto_width hθ)
  let c := (gram (M.ordinary x) M.w M.b).det.valuation
  let b := Fintype.card H * Fintype.card D ^ 2 + Fintype.card D
  filter_upwards [ht,fixed_packet_small (finrank ℚ E) c b finrank_pos hθ.le he hh hε] with k hk hc
  obtain ⟨a,ha',g,t,ht⟩ := hk
  obtain ⟨A⟩ := M.exists_packetField p x (t+width θ k) ha
  refine ⟨a,ha',g,t,A,ht,fun L _ hL => ?_⟩
  obtain ⟨hdis,_,_,hm,hm'⟩ := A.two_packets hL g (M.candidate_level_ne p x ht)
  refine ⟨hdis,hm'.symm,?_⟩
  rw [hm]
  apply hc _ t (Nat.pos_of_ne_zero (M.stabilizer p x _).index_ne_zero_of_finite) ht.2.2.2.2.2
  simpa only [max_self] using ht.2.2.1

end
end ZilberPink.Trace.Markings
