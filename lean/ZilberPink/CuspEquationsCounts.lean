import ZilberPink.CuspEquationsBounds
import ZilberPink.CuspEquationsTuple

/-!
# Local equations for the count of simultaneous Hodge classes

The count is independent of the logarithmic branch in the applications.
The implication for a tuple always gives one common branch for its
vectors, so the resulting lower bound counts distinct vectors.
-/

namespace ZilberPink.Coordinates.JointCusp.Pencils

open WeightEstimate WeightDescent Matrix HodgeMinors Set Filter NormedSpace ComplexGerms
open scoped Topology

variable {k d r : ℕ} {N : Fin k → Mat r} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H F : Vec k × Vec d → Mat r} (h : JointCusp.Pencils 0 a Q H (fun i => exp (N i)))
    (hn : Logs N) (hF : Unwinds a H N F) (ho : BoundedOffsets a Q H N)
include h hn hF ho

theorem count_equations (K l : ℕ) {f : Vec k × Vec d → ℕ}
    (hf : ∀ᶠ x in 𝓝 (0:Vec k × Vec d), ∀ z, down z = x.1 →
      (boundedVectors a Q (H (z,x.2)) K).Finite ∧ (boundedVectors a Q (H (z,x.2)) K).ncard = f x) :
    ∃ A : Set (Vec k × Vec d), ZerosAt A 0 ∧ ∀ᶠ x in 𝓝 0, divisor x ≠ 0 → (x ∈ A ↔ l ≤ f x) := by
  classical
  obtain ⟨D⟩ := exists_chains (hn.rational_ray 1) (nilpotent_generator hn.commute hn.nilp _)
  have hg := h.grading hn hF (fun _ => zero_lt_one) D
  obtain ⟨C,S,hS⟩ := ho K
  let T := S.filter fun v => Integral v ∧ (pairing Q v v).re ≤ K ∧ v ∈ D.level 0
  let L := T.powerset.filter (fun U => l ≤ U.card)
  have hL (U : ↥L) (v : ↥U.val) : Integral v.val ∧ (pairing Q v.val v.val).re ≤ K ∧ v.val ∈ D.level 0 :=
    (Finset.mem_filter.mp ((Finset.mem_powerset.mp (Finset.mem_filter.mp U.property).1) v.property)).2
  choose A hA ha using fun U : ↥L => hg.tuple_equations (p := 0) (by simp) hF
    (fun v => (hL U v).1) (fun v => (hL U v).2.2) C
  refine ⟨⋃ U : ↥L, A U,by simpa using ZerosAt.biUnion Finset.univ A (fun U _ => hA U),?_⟩
  filter_upwards [hS,lifts_large (C+1),hf,eventually_all.mpr ha] with x hS hl hf ha hx
  let z := lifts x.1
  have hz : down z = x.1 := down_lifts (divisor_ne.mp hx)
  constructor
  · intro ha'
    obtain ⟨U,hU⟩ := mem_iUnion.mp ha'
    obtain ⟨q,hq,hv⟩ := (ha U z hz).2 hU
    have hu : (U.val : Set (Vec r)) ⊆ boundedVectors a Q (H (q,x.2)) K := by
      intro u hu
      have h := hL U ⟨u,hu⟩
      exact ⟨h.1,hv ⟨u,hu⟩,h.2.1⟩
    have hh := ncard_le_ncard hu (hf _ hq).1
    rw [ncard_coe_finset,(hf _ hq).2] at hh
    exact (Finset.mem_filter.mp U.property).2.trans hh
  intro hu
  let U := (hf z hz).1.toFinset
  have hv (v : ↥U) : v.val ∈ boundedVectors a Q (H (z,x.2)) K := (Set.Finite.mem_toFinset _).mp v.property
  have he (v : ↥U) := hS hx v.val (hv v)
  have hU : U ∈ L := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,?_⟩
    · intro v hv'
      let b : ↥U := ⟨v,hv'⟩
      obtain ⟨hs,c,hc,hh⟩ := he b
      exact Finset.mem_filter.mpr ⟨hs,(hv b).1,(hv b).2.2,h.level_of_offset hn D (hv b).1 (hl hx) hc hh⟩
    rw [← ncard_coe_finset,show (U:Set (Vec r)) = _ from Set.Finite.coe_toFinset _,(hf z hz).2]
    exact hu
  exact mem_iUnion.mpr ⟨⟨U,hU⟩,(ha ⟨U,hU⟩ z hz).1 (fun v => (hv v).2.1) (fun v => (he v).2)⟩

end ZilberPink.Coordinates.JointCusp.Pencils
