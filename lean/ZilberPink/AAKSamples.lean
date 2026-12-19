import ZilberPink.AAKPoints
import ZilberPink.AAKVelocity

/-!
# Simultaneous graph sampling on varying subvarieties

Use any sequence of centers on subvarieties of the same
dimension tending to an interior point of a fixed graph
patch. No arithmetic conditions on the subvarieties are
needed. Base separation, if available at the centers, is
preserved at the new threshold.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set Sampling Precision
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n m d : ℕ} {M : ProjectiveModel X n}
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g h : ℝ} {b : ℕ → X} {x : X} {Z : ℕ → Subvariety X}
    {j : Fin n} {F : X → Vec m} {P : Matrix (Fin n) (Fin m) ℂ}

omit [IrreducibleSpace X] in
theorem Near.eventually_of_tendsto {S : X → Prop} (h : M.Near x S)
    (ht : Tendsto (M.point ∘ b) (L : Filter ℕ) (𝓝 (M.point x))) :
    ∀ᶠ a in (L : Filter ℕ), S (b a) := ht.eventually ((M.eventually_point_iff x (S ∘ M.value)).mpr h)

theorem exists_samples_near (hs : M.Smooth) (hu : 0 ≤ h ∧ Tendsto u (L : Filter ℕ) atTop)
    (hg : h < g) (hc : ((5*(2+m) : ℕ) : ℝ) ≤ g)
    (ht : Tendsto (M.point ∘ b) (L : Filter ℕ) (𝓝 (M.point x)))
    (hj : M.rep x j ≠ 0) (hF : M.GermAnalytic F x)
    (hp : M.Near x (fun t => P.mulVec (F t) = M.chart j t))
    (hz : ∀ᶠ a in (L : Filter ℕ), b a ∈ (Z a : Set X)) (hd : ∀ᶠ a in (L : Filter ℕ), (Order.height (Z a)).toNat = d) :
    ∃ (y : ℕ → X) (s : Fin d → Fin n) (W : ℕ → Matrix (Fin m) (Fin d) ℂ),
      Tendsto (M.point ∘ y) (L : Filter ℕ) (𝓝 (M.point x)) ∧
      (∀ i, Negligible L u h (fun a => M.chart j (b a) i - M.chart j (y a) i)) ∧
      Samples L u g (F ∘ y) W ∧ (M.BaseSamples L u h j Z b → M.BaseSamples L u g j Z y) ∧
      ∀ᶠ a in (L : Filter ℕ), y a ∈ (Z a : Set X) ∧ M.rep (y a) j ≠ 0 ∧
        ∃ B : M.ImmersedPlot (Z a) (y a) d, B.GraphBasis j F P s (W a) := by
  obtain ⟨y,s,W,hy,hclose,hW⟩ := exists_graph_points hs hu hg ht hj hF hp hz hd
  have hu' : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop := ⟨hu.1.trans hg.le,hu.2⟩
  have hb : Tendsto (M.chart j ∘ b) (L : Filter ℕ) (𝓝 (M.chart j x)) := (M.continuousAt_chart hj).tendsto.comp ht
  have hm : Tendsto (F ∘ y) (L : Filter ℕ) (𝓝 (F x)) := hF.continuousAt.tendsto.comp hy
  refine ⟨y,s,W,hy,hclose,⟨fun i => moderate_of_limit hu' (tendsto_pi_nhds.mp hm i),?_,?_⟩,
    fun h => h.move hu hg.le (fun i => moderate_of_limit hu (tendsto_pi_nhds.mp hb i))
      (hW.mono fun _ h => ⟨h.1,h.2.1⟩) hclose,hW.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩⟩
  · obtain ⟨C,hC,hb⟩ := hF.bound_graphBasis hj
    have ht : ∀ᶠ a in (L : Filter ℕ), ∀ i, ‖(W a).col i‖ ≤ C := by
      filter_upwards [hb.eventually_of_tendsto hy,hW] with a hh he
      obtain ⟨B,hB⟩ := he.2.2.1
      exact hh d _ B P s _ hB
    intro i j
    apply (moderate_const hu' (C : ℂ)).of_norm_le
    filter_upwards [ht] with a ha
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hC]
    exact (norm_le_pi_norm ((W a).col j) i).trans (ha j)
  intro q hq hv i
  apply negligible_of_penalty (n := n) hu' hc _ hv
  filter_upwards [hW,hq.eventually_tests] with a ha hq
  exact ha.2.2.2 _ hq i

end
end ZilberPink.Coordinates.ProjectiveModel
