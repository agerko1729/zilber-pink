import ZilberPink.ZTLines
import ZilberPink.ZTAnnulus

/-!
# Uniform comparison on compact sets of a connected cover

Negativity on one neighborhood propagates uniformly for
the entire class of functions tested on holomorphic disks.
-/

namespace ZilberPink.Coordinates.TraceBound

open Set Filter
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {Y : Type*} [TopologicalSpace Y] {π : Y → M.Points}

structure Tests (π : Y → M.Points) (u : Y → ℝ) : Prop where
  negative : ∀ y, u y < 0
  line : ∀ L : ℂ → Y, ∀ z, ContinuousAt L z → M.HolomorphicCurveAt (M.value ∘ π ∘ L) z →
    ContinuousAt (u ∘ L) z ∧ PuncturedLine.MaximumGerm (u ∘ L) z

def Controls (π : Y → M.Points) (K S : Set Y) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ u, Tests π u → ∀ c : ℝ, 0 < c →
    (∀ y ∈ K, u y ≤ -c) → ∀ y ∈ S, u y ≤ -(a * c)

variable {K S T : Set Y}

omit [IrreducibleSpace X] in
theorem Controls.union (h : Controls π K S) (h' : Controls π K T) : Controls π K (S ∪ T) := by
  obtain ⟨a, ha, h⟩ := h
  obtain ⟨b, hb, h'⟩ := h'
  refine ⟨min a b, lt_min ha hb, fun u hu c hc he y hy => ?_⟩
  rcases hy with hy | hy
  · exact (h u hu c hc he y hy).trans (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_left ..) hc.le))
  exact (h' u hu c hc he y hy).trans (neg_le_neg (mul_le_mul_of_nonneg_right (min_le_right ..) hc.le))

variable [PreconnectedSpace Y]

theorem controls_nhds (hs : M.SmoothOfDim d) (hπ : IsLocalHomeomorph π) {p : Y} (hk : K ∈ 𝓝 p)
    (y : Y) : ∃ U ∈ 𝓝 y, Controls π K U := by
  let G := {y : Y | ∃ U ∈ 𝓝 y, Controls π K U}
  have hn : G.Nonempty := ⟨p, K, hk, 1, zero_lt_one, fun _ _ _ _ h => by simpa only [one_mul] using h⟩
  have ho : IsOpen G := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨U, hU, he⟩
    filter_upwards [eventually_mem_nhds_iff.mpr hU] with z hz
    exact ⟨U, hz, he⟩
  have hc : IsClosed G := isClosed_of_closure_subset fun x hx => by
    obtain ⟨T,hT,ht⟩ := local_lines hs hπ x
    obtain ⟨z,hz,S,hS,a,ha,h⟩ := mem_closure_iff_nhds.mp hx _ hT
    obtain ⟨δ,hd,hd',hl⟩ := ht z hz S hS
    refine ⟨T,hT,a * δ / 2, by positivity, fun u hu c hc he q hq => ?_⟩
    obtain ⟨L,h₁,h₂,h₃⟩ := hl q hq
    have h₄ := PuncturedLine.transfer_to_one (u := u ∘ L) (mul_pos ha hc) hd hd'
      (fun t ht => hu.line L t (h₃ t ht).1 (h₃ t ht).2)
      (fun t ht => h u hu c hc he _ (h₂ t ht)) (fun t _ => (hu.negative _).le)
    rw [Function.comp_apply, h₁, show a * c * δ / 2 = a * δ / 2 * c by ring] at h₄
    exact h₄
  change y ∈ G
  rw [IsClopen.eq_univ ⟨hc,ho⟩ hn]
  trivial

theorem controls_compact (hs : M.SmoothOfDim d) (hπ : IsLocalHomeomorph π) {p : Y} (hk : K ∈ 𝓝 p)
    (hT : IsCompact T) : Controls π K T := by
  classical
  choose U hU h using controls_nhds hs hπ hk
  obtain ⟨s,_,hs'⟩ := hT.elim_nhds_subcover U fun y _ => hU y
  have hu (t : Finset Y) : Controls π K (⋃ y ∈ t, U y) := by
    induction t using Finset.induction with
    | empty =>
      simp only [Finset.notMem_empty, iUnion_false, iUnion_empty]
      exact ⟨1, zero_lt_one, fun _ _ _ _ _ _ he => he.elim⟩
    | insert a t ha ih =>
      rw [Finset.set_biUnion_insert]
      exact (h a).union ih
  obtain ⟨a,ha,hb⟩ := hu s
  exact ⟨a, ha, fun u h c hc he y hy => hb u h c hc he y (hs' hy)⟩

end ZilberPink.Coordinates.TraceBound
