import ZilberPink.ZLCost
import ZilberPink.ZLEquations
import ZilberPink.ZariskiDensity

/-!
# Enlarging the sampled subvariety by exact low equations

The required base sampling property concerns every low polynomial
in normalized coordinates. The resulting component is arithmetic,
has subpower chart cost and satisfies every residue relation.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)

theorem subset_closed_of_near {Y : Subvariety X} {D : Set X} (hD : IsClosed D)
    {x : X} (hx : x ∈ (Y : Set X)) (h : M.Near x (fun y => y ∈ (Y : Set X) → y ∈ D)) :
    (Y : Set X) ⊆ D := by
  by_contra hn
  have hc : M.point x ∈ closure (M.value ⁻¹' ((Y : Set X) \ D)) := by
    rw [M.closure_diff hD hn]
    exact hx
  have hv : ∀ᶠ y in 𝓝 (M.point x), M.value y ∈ (Y : Set X) → M.value y ∈ D :=
    (M.eventually_point_iff _ _).mpr h
  obtain ⟨_,⟨hy,hd⟩,ht⟩ := ((mem_closure_iff_frequently.mp hc).and_eventually hv).exists
  exact hd (ht hy)

structure BaseSamples (L : Ultrafilter ℕ) (u : ℕ → ℕ) (g : ℝ) (j : Fin n)
    (Z : ℕ → Subvariety X) (x : ℕ → X) : Prop where
  mem : ∀ᶠ a in (L : Filter ℕ), x a ∈ (Z a : Set X) ∧ M.rep (x a) j ≠ 0
  test : ∀ q : ℕ → JetRing n, LowHeight L u q →
    Negligible L u g (fun a => eval (M.chart j (x a)) (q a)) →
      ∀ᶠ a in (L : Filter ℕ), ∀ y ∈ (Z a : Set X), M.rep y j ≠ 0 → eval (M.chart j y) (q a) = 0

variable {M} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {j : Fin n}
    {Z : ℕ → Subvariety X} {x : ℕ → X} (h : M.BaseSamples L u g j Z x)

include h in
theorem BaseSamples.gap : Gap L u g (M.chart j ∘ x) := by
  intro q hq hn
  filter_upwards [h.mem,h.test q hq hn] with a ha he
  exact he _ ha.1 ha.2

include h in
theorem BaseSamples.contained (N : Locus.MaximalSystem L u (M.chart j ∘ x)) :
    ∀ᶠ a in (L : Filter ℕ), Z a ∈ inside (M.chartCut j (N.equations a)) := by
  have he (i) (hi : i ∈ N.s) : ∀ᶠ a in (L : Filter ℕ), ∀ y ∈ (Z a : Set X),
      M.rep y j ≠ 0 → eval (M.chart j y) (N.p a i) = 0 := by
    refine h.test _ (N.system.low i) ((negligible_zero L u g).congr ?_)
    exact N.system.zero.mono fun a ha => (ha i hi).symm
  filter_upwards [(eventually_all_finset N.s).mpr he] with a ha y hy hyj
  exact (N.equations_iff a _).mpr fun i hi => ha i hi y hy hyj

/-- An internal irreducible component through the samples. -/
structure BaseLocus (L : Ultrafilter ℕ) (u : ℕ → ℕ) (j : Fin n)
    (Z : ℕ → Subvariety X) (x : ℕ → X) where
  N : Locus.MaximalSystem L u (M.chart j ∘ x)
  Y : ℕ → Subvariety X
  component : ∀ᶠ a in (L : Filter ℕ), Y a ∈ maximalMembers (inside (M.chartCut j (N.equations a)))
  contains : ∀ᶠ a in (L : Filter ℕ), Z a ≤ Y a

include h in
theorem BaseSamples.exists_locus (hu : Tendsto u (L : Filter ℕ) atTop) :
    Nonempty (BaseLocus (M := M) L u j Z x) := by
  classical
  letI := M.noetherian
  obtain ⟨N⟩ := Locus.exists_maximalSystem hu (M.chart j ∘ x)
  have he (a) : ∃ Y, Z a ∈ inside (M.chartCut j (N.equations a)) →
      Y ∈ maximalMembers (inside (M.chartCut j (N.equations a))) ∧ Z a ≤ Y := by
    by_cases ha : Z a ∈ inside (M.chartCut j (N.equations a))
    · obtain ⟨Y,hy,hz⟩ := exists_maximal_inside (M.isClosed_chartCut j _) ha
      exact ⟨Y,fun _ => ⟨hy,hz⟩⟩
    exact ⟨Z a,fun h' => (ha h').elim⟩
  choose Y hY using he
  have ht := (h.contained N).mono fun a ha => hY a ha
  exact ⟨⟨N,Y,ht.mono fun _ h' => h'.1,ht.mono fun _ h' => h'.2⟩⟩

variable (B : BaseLocus (M := M) L u j Z x)
include h

theorem BaseLocus.small (hu : Tendsto u (L : Filter ℕ) atTop) (hM : M.StableOverAlgebraics) :
    Subpower L (M.chartCost ∘ B.Y) u ∧
      ∀ᶠ a in (L : Filter ℕ), Chow.DefinedOverAlgebraics M.chow (B.Y a : Set X) := by
  obtain ⟨hb,hb'⟩ := M.subpower_chartCost (Y := B.Y) (j := fun _ => j) (B.N.low_equations hu) (by
    filter_upwards [h.mem,B.contains,B.component] with a ha hle hc
    exact ⟨⟨x a,hle ha.1,ha.2⟩,hc⟩)
  exact ⟨hb,hb'.mono fun _ h' => hM.defined_of_chartBounded h'.choose_spec⟩

theorem BaseLocus.vanishes (hu : Tendsto u (L : Filter ℕ) atTop)
    {q : ℕ → JetRing n} (hq : LowHeight L u q)
    (he : ∀ᶠ a in (L : Filter ℕ), eval (M.chart j (x a)) (q a) = 0) :
    ∀ᶠ a in (L : Filter ℕ), ∀ y ∈ (B.Y a : Set X), M.rep y j ≠ 0 → eval (M.chart j y) (q a) = 0 := by
  filter_upwards [h.mem,B.contains,B.component,B.N.local_zero hu q hq he] with a ha hle hc hv
  refine M.subset_closed_of_near (M.isClosed_chart_equation j (q a)) (hle ha.1) ?_
  refine ⟨j,ha.2,_,hv,fun y hy hm hY _ => ?_⟩
  exact hm ((B.N.equations_iff a _).mp (hc.1 hY hy))

theorem BaseLocus.residue_iff (hu : Tendsto u (L : Filter ℕ) atTop)
    {q : ℕ → JetRing n} (hq : LowHeight L u q) :
    Negligible L u g (fun a => eval (M.chart j (x a)) (q a)) ↔
      ∀ᶠ a in (L : Filter ℕ), q a ∈ M.chartIdeal j (B.Y a : Set X) := by
  simp only [mem_chartIdeal]
  constructor
  · exact fun he => B.vanishes h hu hq (h.gap q hq he)
  intro he
  apply (negligible_zero L u g).congr
  filter_upwards [h.mem,B.contains,he] with a ha hle hv
  exact (hv _ (hle ha.1) ha.2).symm

end
end ZilberPink.Coordinates.ProjectiveModel
