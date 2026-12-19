import ZilberPink.AAQSeparated
import ZilberPink.AAKHorizontal

/-!
# Quantitative base samples on a stable model

The exponent depends only on the model. With compact
classical points the sequence converges along the
ultrafilter in the base, and any chart at the limit works.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}

variable {c : ℕ} {b : ℕ → X}

theorem baseSamples_of_separated (hu : Tendsto u (L : Filter ℕ) atTop)
    (h : ∀ᶠ a in (L : Filter ℕ), M.SeparatedTests (Z a) (u a) ((u a : ℝ)^c) (b a))
    (hj : ∀ᶠ a in (L : Filter ℕ), M.rep (b a) j ≠ 0) : M.BaseSamples L u c j Z b := by
  refine ⟨(h.and hj).mono fun _ ha => ⟨ha.1.1,ha.2⟩,fun p hp he => ?_⟩
  obtain ⟨r,hr,hv⟩ := he
  filter_upwards [h,hj,hv,hp.eventually_tests,hu.eventually (eventually_gt_atTop 1)] with a ha hj hv hp hu
  apply (M.mem_chartIdeal _ _ _).mp
  by_contra hn
  have hlow := ha.2 j hj _ hp hn
  have hh : Real.exp (-((u a : ℝ)^r)) < Real.exp (-((u a : ℝ)^c)) := by
    rw [Real.exp_lt_exp,neg_lt_neg_iff,← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast hu) hr
  exact hh.not_ge (hlow.trans hv)

variable [IrreducibleSpace X] (hM : M.StableOverAlgebraics)

include hM in
theorem StableOverAlgebraics.exists_base_samples :
    ∃ c : ℕ, ∀ (L : Ultrafilter ℕ) (u : ℕ → ℕ) (Z : ℕ → Subvariety X),
      Tendsto u (L : Filter ℕ) atTop → (∀ᶠ a in (L : Filter ℕ), Z a ∈ M.chartBounded (u a)) →
      ∃ b : ℕ → X, (∀ᶠ a in (L : Filter ℕ), M.SeparatedTests (Z a) (u a) ((u a : ℝ)^c) (b a)) ∧
        ∀ j, (∀ᶠ a in (L : Filter ℕ), M.rep (b a) j ≠ 0) → M.BaseSamples L u c j Z b := by
  classical
  obtain ⟨c,hc⟩ := hM.exists_separated_tests
  refine ⟨c,fun L u Z hu hz => ?_⟩
  let P := fun a x => M.SeparatedTests (Z a) (u a) ((u a : ℝ)^c) x
  have he : ∀ᶠ a in (L : Filter ℕ), ∃ x, P a x := by
    filter_upwards [hu.eventually hc,hz] with a ha hz
    exact ha _ hz
  let b := fun a => if h : ∃ x, P a x then h.choose else Classical.arbitrary X
  have hb : ∀ᶠ a in (L : Filter ℕ), P a (b a) := by
    filter_upwards [he] with a ha
    unfold b
    rw [dif_pos ha]
    exact ha.choose_spec
  exact ⟨b,hb,fun _ hj => baseSamples_of_separated hu hb hj⟩

include hM in
theorem StableOverAlgebraics.exists_convergent_samples (hc : M.ClassicallyCompact) :
    ∃ c : ℕ, ∀ (L : Ultrafilter ℕ) (u : ℕ → ℕ) (Z : ℕ → Subvariety X),
      Tendsto u (L : Filter ℕ) atTop → (∀ᶠ a in (L : Filter ℕ), Z a ∈ M.chartBounded (u a)) →
      ∃ (b : ℕ → X) (x : X), Tendsto (M.point ∘ b) (L : Filter ℕ) (𝓝 (M.point x)) ∧
        ∀ j, M.rep x j ≠ 0 → M.BaseSamples L u c j Z b := by
  haveI := M.compactSpace_points_iff.mpr hc
  obtain ⟨c,hs⟩ := hM.exists_base_samples
  refine ⟨c,fun L u Z hu hz => ?_⟩
  obtain ⟨b,_,hb⟩ := hs L u Z hu hz
  obtain ⟨x,_,hx⟩ := isCompact_univ.ultrafilter_le_nhds (L.map (M.point ∘ b)) (by simp)
  refine ⟨b,M.value x,hx,fun j hj => hb j ?_⟩
  have hh : M.Near (M.value x) (fun y => M.rep y j ≠ 0) :=
    ⟨j,hj,univ,univ_mem,fun _ h _ => h⟩
  exact hh.eventually_of_tendsto hx

end
end ZilberPink.Coordinates.ProjectiveModel
