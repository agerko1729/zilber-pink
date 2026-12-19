import ZilberPink.PointSheetDisplaced

/-!
# Excluding missing chart points at a negligible distance

The boundary has fixed arithmetic equations. The gap at the
sample rules out an encounter with that boundary even if the
samples have no limit in the base.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}


variable {M} [IrreducibleSpace X] {y : ℕ → X} {g : ℝ}
    (h : M.BaseSamples L u g j Z y) (hM : M.StableOverAlgebraics)
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => M.chart j (y a) i))
    (hj : ∃ x ∈ (whole X : Set X), M.rep x j ≠ 0)

include h hM hu hm in
theorem BaseSamples.near_affinePiece {v : ℕ → Vec n}
    (hv : ∀ᶠ a in (L : Filter ℕ), v a ∈ PrimeChart.locus (M.chartPrime j (whole X) hj))
    (he : ∀ i, Negligible L u g (fun a => M.chart j (y a) i - v a i)) :
    ∀ᶠ a in (L : Filter ℕ), v a ∈ M.affinePiece j (whole X) := by
  classical
  obtain ⟨E,hE,hp⟩ := hM.chart_boundary hj
  by_contra hn
  have hf (p) (ht : p ∈ E) : ∀ᶠ a in (L : Filter ℕ), eval (M.chart j (y a)) p = 0 := by
    have hq := lowHeight_const hu.2 (hE p ht)
    apply h.gap (fun _ => p) hq
    apply (hq.eval hu hm he).2.congr
    filter_upwards [hv,Ultrafilter.eventually_not.mpr hn] with a hv hn
    have hz : eval (v a) p = 0 := Classical.byContradiction (fun he => hn ((hp _ hv).mpr ⟨p,ht,he⟩))
    rw [hz,sub_zero]
    rfl
  obtain ⟨a,ha,he⟩ := (h.mem.and ((eventually_all_finset E).mpr hf)).exists
  have hv : M.chart j (y a) ∈ PrimeChart.locus (M.chartPrime j (whole X) hj) :=
    fun p ht => (M.mem_chartPrime _ _ _ _).mp ht _ (mem_univ _) ha.2
  obtain ⟨p,ht,hn⟩ := (hp _ hv).mp ⟨y a,mem_univ _,ha.2,rfl⟩
  exact hn (he p ht)

include h hM hu hm in
theorem BaseSamples.ball_affinePiece {r : ℕ → ℝ} (hr : NegligibleNorm L u g r) :
    ∀ᶠ a in (L : Filter ℕ), ∀ v ∈ PrimeChart.locus (M.chartPrime j (whole X) hj),
      dist (M.chart j (y a)) v ≤ r a → v ∈ M.affinePiece j (whole X) := by
  classical
  by_contra hn
  have hb := Ultrafilter.eventually_not.mpr hn
  push Not at hb
  let P := fun a v => v ∈ PrimeChart.locus (M.chartPrime j (whole X) hj) ∧
    dist (M.chart j (y a)) v ≤ r a ∧ v ∉ M.affinePiece j (whole X)
  let v := fun a => if hv : ∃ w, P a w then hv.choose else 0
  have hv : ∀ᶠ a in (L : Filter ℕ), P a (v a) := by
    filter_upwards [hb] with a ha
    have he : ∃ w, P a w := ha
    simpa only [v,dif_pos he] using he.choose_spec
  have he : NegligibleNorm L u g (fun a => M.chart j (y a) - v a) := by
    apply hr.of_le
    filter_upwards [hv] with a ha
    rw [← dist_eq_norm,Real.norm_eq_abs]
    exact ha.2.1.trans (le_abs_self _)
  obtain ⟨a,ha,ht⟩ := (hv.and (h.near_affinePiece hM hu hm hj (hv.mono fun _ h => h.1)
    ((negligibleNorm_vec hu).mp he))).exists
  exact ha.2.2 ht


end
end ZilberPink.Coordinates.ProjectiveModel
