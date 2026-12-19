import ZilberPink.GaloisPacketCost
import ZilberPink.GaloisPacketMarking
import ZilberPink.AAMDepth

namespace ZilberPink.Trace.Markings

open RiemannCover GaloisPacket IntermediateField Set Function Module
open scoped Topology
noncomputable section

variable {W F H D T Γ : Type*} [Group W] [Group F] [TopologicalSpace F] [Group Γ]
    [Fintype D] [DecidableEq D] [Fintype T] (M : Markings W F H D T Γ)
    {E : SubfieldQ} (p : E.fixingSubgroup →* M.kernel) (x : M.State) (m : ℕ)

open Filter

variable [Fintype H]

theorem candidate_level_ne {I : Type*} {s q : I → ℕ} {i : I} {g : E.fixingSubgroup} {t : ℕ} {a : W}
    (h : M.Candidate (fun _ => p) x a s q i g t) : M.level (t + s i) (p g • x) ≠ M.level (t + s i) x := by
  intro he
  have hc := congrArg (fun v => coefficient v M.e (M.ι a)) he
  dsimp only at hc
  rw [M.level_coefficient,M.level_coefficient] at hc
  obtain ⟨hs,_,_,hn,hv,_⟩ := h
  have hb := (precision_iff hn (t+s i)).mp hc
  rw [hv] at hb
  omega

theorem candidate_of_not_fixed_over_field
    (hd : (gram (M.ordinary x) M.w M.b).det ≠ 0) (h : ¬ ∀ g, p g • x = x)
    {I : Type*} {s : I → ℕ} {l : Filter I} (hs : Tendsto s l atTop) :
    ∀ᶠ i in l, ∃ a ∈ tests M.u M.w, ∃ (g : E.fixingSubgroup) (t : ℕ),
      M.Candidate (fun _ => p) x a s s i g t := by
  push Not at h
  obtain ⟨g,hg⟩ := h
  have hb : ¬ ∀ n, ∃ m ≥ n, M.level m (p g • x) = M.level m x :=
    fun he => hg (M.state_eq_of_unbounded_levels he)
  push Not at hb
  obtain ⟨n,hn⟩ := hb
  letI : MulAction E.fixingSubgroup M.State := MulAction.compHom M.State p
  filter_upwards [hs.eventually (eventually_ge_atTop 1),hs.eventually (eventually_ge_atTop n)] with i hi hn'
  obtain ⟨d,hu,_,_,j,_,a,ha,t,ht,ht',he,hv,hb⟩ := discrepancy_and_orbit_bound
    (Γ := E.fixingSubgroup) (X := M.ordinary) (z := x) M.generates (fun k => M.ordinary_normalized (p k • x))
    hd (fun k => M.agree_four (p k) x) (fun k => M.displacement (p k)) (s i) (s i)
    ⟨g,M.level_eq_iff.not.mp (hn _ hn')⟩
  refine ⟨a,ha,j,t,hi,(le_max_left _ _).trans ht,?_,he,hv,?_⟩
  · exact ht'.trans (Nat.add_le_add_right (max_le_max_left (s i) hu.le) _)
  rw [M.stabilizer_index]
  exact hb

omit [Fintype H] in
theorem finite_of_packet_fixed (hf : (M.kernel.subtype.comp p).range.FiniteIndex) (h : ∀ g, p g • x = x) :
    (range (fun g : Γ => coefficient x.full M.e ∘ M.α g⁻¹)).Finite := by
  let S := (M.kernel.subtype.comp p).range
  haveI : S.FiniteIndex := hf
  have hs : S ≤ M.kernel := by rintro _ ⟨g,rfl⟩; exact (p g).property
  refine M.finite_orbit_of_precision x S hs fun n => ⟨n,le_rfl,?_⟩
  rintro ⟨_,g,rfl⟩
  exact congrArg (M.level n) (h g)

end
end ZilberPink.Trace.Markings
