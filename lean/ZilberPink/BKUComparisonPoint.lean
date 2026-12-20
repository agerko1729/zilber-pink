import ZilberPink.BKUAlgebraicFlag
import ZilberPink.ABCCompare

/-!
# The unrestricted comparison forces orbit rank zero at an arithmetic flag
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

/-- A filtration with a basis over the algebraic numbers in each
integral marking. The splitting itself need not be the chosen basis. -/
def AlgebraicFlagAt (V : Variation M r) (x : X) : Prop :=
  ∀ i, x ∈ V.patch i → ∃ B : Mat r, B.det ≠ 0 ∧ (∀ j k, IsAlgebraic ℚ (B j k)) ∧
    ∀ k, step V.label (V.H i x) k = step V.label B k

omit [IrreducibleSpace X] in
theorem MarkedGraph.point_rank_zero_of_algebraic_flag {Y : Subvariety X}
    (q : V.MarkedGraph Y) (hy : (Y : Set X) = {x})
    {a : Vec m} {C : Specialization.Chart a q.t} (hc : C.Regular)
    (D : DeRhamComparison C.g q.Ψ (q.S ∘ q.p))
    (hr : (0 : Vec q.t) ∈ closure {v | q.Representative v})
    (hf : V.AlgebraicFlagAt x) : V.pointOrbitRank x = 0 := by
  have he : ∀ᶠ t in 𝓝 0, q.base (q.p t) = x := by
    simpa only [hy,mem_singleton_iff] using q.lands
  have hx : q.base 0 = x := by simpa only [q.center] using he.self_of_nhds
  have hi : x ∈ V.patch q.i := hx ▸ q.mem
  obtain ⟨B,hB,hb,hk⟩ := hf q.i hi
  have ht : Tendsto q.p (𝓝 0) (𝓝 0) := by simpa only [q.center] using q.holomorphic.continuousAt.tendsto
  have hS : ∀ᶠ t in 𝓝 0, ∀ k, step V.label (q.S (q.p t)) k = step V.label B k := by
    filter_upwards [he,ht.eventually q.frame.flags] with t het hs k
    rw [hs.2,comp_apply,het,hk]
  have hm := (q.relationsPersist_of_deRham hc D).2
  have hu := (eventually_range_derivativeAt_eq q.marking q.identity hm).and he
  obtain ⟨v,⟨hv,hev⟩,hid,W,_,_,hw,G,hG,hl,hn⟩ := mem_closure_iff_nhds.mp hr _ hu
  obtain ⟨_,hle⟩ := hn.self hw
  rw [hev] at hle
  rw [V.chart_orbitRank hi,parabolicSpace_eq_of_step_eq hk]
  apply Filtered.rank_eq_zero_of_le
  exact ((lieSpace_mono (V.markedGroup_rational hi) hG hle).trans (hl.trans (hv hid).le)).trans
    (q.tangent_le_of_algebraic_flag D hB hb hS)

theorem HasDisplacedPatches.rank_zero_of_algebraic_flag {A : Set X} (h : V.HasDisplacedPatches A)
    (hM : M.StableOverAlgebraics) (hx : x ∈ A) (ha : Chow.DefinedOverAlgebraics M.chow {x})
    (hf : V.AlgebraicFlagAt x) : V.pointOrbitRank x = 0 := by
  letI := M.t1
  let Z := ZilberPink.point x
  obtain ⟨d,L,D,hD⟩ := h x hx
  let I : Ultrafilter ℕ := Ultrafilter.of atTop
  have hI : (I : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  have hu : Tendsto id (I : Filter ℕ) atTop := tendsto_id.mono_left hI
  obtain ⟨g,hg,he⟩ := hD I id hI hu 0
  have hrep : D.HasRepresentatives hM Z := by
    apply D.hasRepresentatives_of_low
    refine .of_forall fun w hw hew _ => ?_
    change L.g (L.q w) = x at hw
    rw [hw] at hew
    rw [← hew]
    exact D.lowComparisonAt_of_constant ⟨hg.le,hu⟩ (he (fun _ => x) tendsto_const_nhds)
  obtain ⟨E,_,hne,ht⟩ := M.generic_immersedPlot Z
  obtain ⟨y,hy,he'⟩ := Set.not_subset.mp hne
  change y = x at hy
  subst y
  obtain ⟨T⟩ := ht x (mem_singleton _) he'
  obtain ⟨w,h',hq,hw,_,C,hp,hc,_,hv⟩ := D.exists_chart_with_representatives hM Z T hrep
  obtain ⟨H⟩ := D.comparison h' hq C hc hp
  let b := (D.frameChart h' hq).restrict C hp hw
  have hy : (hM.envelope Z : Set X) = {x} := by rw [(hM.envelope_eq_iff Z).mpr ha]; rfl
  exact b.point_rank_zero_of_algebraic_flag hy hc H hv hf

end
end ZilberPink.Coordinates.Variation
