import ZilberPink.ABDDisplace

/-!
# Sequential displacement implies ordinary graph representatives

If ordinary representatives failed arbitrarily close to the
center, one could choose forbidden neighborhoods and then
choose a scale adapted to all of them. The displaced analytic
germs at this scale give a contradiction.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Set
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

/-- For descent, one nonprincipal ultrafilter suffices and the
exponent may depend on the sequence as well as the scale. -/
def SequentialDisplacement : Prop :=
  ∃ I : Ultrafilter ℕ, (I : Filter ℕ) ≤ atTop ∧ ∀ y : ℕ → X,
    Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)) →
    ∀ u : ℕ → ℕ, Tendsto u (I : Filter ℕ) atTop → ∃ g : ℝ, 0 ≤ g ∧ D.HasDisplacedLie I u g y

theorem eventually_specializedAt (hM : M.StableOverAlgebraics) (Y : Subvariety X)
    (hD : D.SequentialDisplacement) :
    ∀ᶠ w in 𝓝 (M.chart L.j x), M.rep (L.g (L.q w)) L.j ≠ 0 → M.chart L.j (L.g (L.q w)) = w →
      M.arithmeticClosure {L.g (L.q w)} = (Y : Set X) → ∃ᶠ z in 𝓝 (D.lift w), D.SpecializedAt Y (D.lift w) z := by
  obtain ⟨I,hI,hD⟩ := hD
  let B := {w | M.rep (L.g (L.q w)) L.j ≠ 0 ∧ M.chart L.j (L.g (L.q w)) = w ∧
    M.arithmeticClosure {L.g (L.q w)} = (Y : Set X) ∧ ∀ᶠ z in 𝓝 (D.lift w), ¬ D.SpecializedAt Y (D.lift w) z}
  have hn : M.chart L.j x ∉ closure B := by
    intro hh
    obtain ⟨w,hw,ht⟩ := mem_closure_iff_seq_limit.mp hh
    let y := L.g ∘ L.q ∘ w
    have hq : Tendsto (L.q ∘ w) (I : Filter ℕ) (𝓝 0) :=
      L.origin ▸ L.analytic.continuousAt.tendsto.comp (ht.mono_left hI)
    have hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)) := by
      have h := L.plot.continuousAt_point.tendsto.comp hq
      rw [Function.comp_apply,L.center] at h
      exact h
    let U := fun a => {z | ¬ D.SpecializedAt Y (D.graph (y a)) z}
    have hU (a) : U a ∈ 𝓝 (D.graph (y a)) := by
      have h : D.graph (y a) = D.lift (w a) := congrArg D.lift (hw a).2.1
      unfold U
      rw [h]
      exact (hw a).2.2.2
    obtain ⟨u,hu,hl⟩ := D.exists_specializingLift_scale hI hM hy (fun a => (hw a).1)
      (fun a => (hw a).2.2.1) hU
    obtain ⟨g,hg,hg'⟩ := hD y hy u hu
    obtain ⟨a,z,hz,he⟩ := (hl g hg hg').exists
    exact hz he
  filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hn] with w hw hj hc he h
  exact hw (subset_closure ⟨hj,hc,he,h⟩)

theorem hasRepresentatives_of_sequential (hM : M.StableOverAlgebraics) (Z : Subvariety X)
    (hD : D.SequentialDisplacement) : D.HasRepresentatives hM Z := by
  filter_upwards [D.eventually_specializedAt hM (hM.envelope Z) hD] with w hw h hq b _ hc he k C hp _
  have hbase : b.base 0 = L.g (L.q w) := congrArg L.g (add_zero _)
  have hj : M.rep (L.g (L.q w)) L.j ≠ 0 := by simpa only [add_zero] using h.chart.self_of_nhds
  apply b.closure_of_specializingLift C hp he
  have hb (z) : b.base (b.π z) = L.g (L.q (FrameTuple.base n r z)) := by
    simp only [b,frameChart,add_sub_cancel]
  rw [show b.θ = D.marking from D.marking_eq h hq]
  exact (hw hj (hbase ▸ hc) (hbase ▸ he)).mono fun z hz => by rw [hb]; exact hz

end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
