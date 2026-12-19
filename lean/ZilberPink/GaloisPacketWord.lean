import ZilberPink.GaloisPacketLogarithm

namespace ZilberPink.Trace.Markings

open RiemannCover GaloisPacket IntermediateField Set Function Module
open scoped Topology
noncomputable section

variable {W F H D T Γ : Type*} [Group W] [Group F] [TopologicalSpace F] [Group Γ]
    [Fintype D] [DecidableEq D] [Fintype T] (M : Markings W F H D T Γ)
    {E : SubfieldQ} (p : E.fixingSubgroup →* M.kernel) (x : M.State) (m : ℕ)

open Filter
variable [Fintype H] [FiniteDimensional ℚ E]

/-- Along an arbitrary ultrafilter of increasing scales one test word works
for the entire construction. Choices of translates and fields precede every tolerance. -/
theorem packets_one_word
    (hf : (M.kernel.subtype.comp p).range.FiniteIndex)
    (ha : ∀ a : W, Continuous (fun g => M.α (p g : Γ) (M.ι a)))
    (hd : (gram (M.ordinary x) M.w M.b).det ≠ 0)
    (hi : ¬ (range (fun g : Γ => coefficient x.full M.e ∘ M.α g⁻¹)).Finite)
    {θ : ℝ} (hθ : 0 < θ) (he : 2 * ((Fintype.card H * Fintype.card D ^ 2 + Fintype.card D : ℕ) : ℝ)*θ < 1)
    {I : Type*} (v : Ultrafilter I) (k : I → ℝ) (hk : Tendsto k (v : Filter I) atTop) :
    let s := width θ ∘ k
    ∃ a ∈ tests M.u M.w, ∃ (g : I → E.fixingSubgroup) (t : I → ℕ) (A : ∀ i, M.PacketField p x (t i+s i)),
      (∀ᶠ i in (v : Filter I), M.Candidate (fun _ => p) x a s s i (g i) (t i)) ∧
      ∀ h ≥ (0:ℝ), ∀ ε > (0:ℝ), ∀ᶠ i in (v : Filter I),
        ∀ (L : SubfieldQ) [FiniteDimensional ℚ L] (hL : (A i).K ≤ L),
          Disjoint (packet hL 1) (packet hL (g i).val) ∧
          mass (packet hL 1) = mass (packet hL (g i).val) ∧
          (1+h+Real.log (k i)+(t i+s i : ℕ))/(mass (packet hL 1)*k i) < ε := by
  classical
  let s := width θ ∘ k
  have ht := M.candidate_of_not_fixed_over_field p x hd (fun h => hi (M.finite_of_packet_fixed p x hf h))
    ((tendsto_width hθ).comp hk)
  have hu : ∀ᶠ i in (v : Filter I), ∃ a : tests M.u M.w, ∃ g t, M.Candidate (fun _ => p) x a.val s s i g t :=
    ht.mono fun _ ⟨a,h,h'⟩ => ⟨⟨a,h⟩,h'⟩
  obtain ⟨a,h⟩ := Ultrafilter.eventually_exists_iff.mp hu
  let Y := fun i g t => M.Candidate (fun _ => p) x a.val s s i g t
  have hy (i : I) : ∃ g t, (∃ g' t', Y i g' t') → Y i g t := by
    by_cases hh : ∃ g t, Y i g t
    · obtain ⟨g,t,ht⟩ := hh
      exact ⟨g,t,fun _ => ht⟩
    exact ⟨1,0,fun h' => (hh h').elim⟩
  choose g t ht' using hy
  let A (i) := (M.exists_packetField p x (t i+s i) ha).some
  have hY := h.mono fun i hv => ht' i hv
  refine ⟨a.val,a.property,g,t,A,hY,fun H₀ hH ε hε => ?_⟩
  let c := (gram (M.ordinary x) M.w M.b).det.valuation
  let b := Fintype.card H * Fintype.card D ^ 2 + Fintype.card D
  filter_upwards [hY,hk.eventually (fixed_packet_small (finrank ℚ E) c b finrank_pos hθ.le he hH hε)]
    with i hcandidate hc L _ hL
  obtain ⟨hdis,_,_,hm,hm'⟩ := (A i).two_packets hL (g i) (M.candidate_level_ne p x hcandidate)
  refine ⟨hdis,hm'.symm,?_⟩
  rw [hm]
  apply hc _ _ (Nat.pos_of_ne_zero (M.stabilizer p x _).index_ne_zero_of_finite) hcandidate.2.2.2.2.2
  simpa only [max_self,s,Function.comp_apply] using hcandidate.2.2.1

end
end ZilberPink.Trace.Markings
