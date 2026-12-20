import ZilberPink.HeckeDegreeUniform
import ZilberPink.AAQBoundary
import ZilberPink.ZOLifts

/-!
# The component through a sequence of points

At a growing scale, the low equations through the samples
give arithmetic components. These respect every fixed
arithmetic closed constraint on the samples.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} (M : ProjectiveModel X n)
    {L : Ultrafilter ℕ} {u k : ℕ → ℕ} {x : ℕ → X} {j : Fin n}

structure SampleLocus (L : Ultrafilter ℕ) (u : ℕ → ℕ) (j : Fin n) (x : ℕ → X)
    extends BaseLocus (M := M) L u j (M.pointsOf x) x where
  valid : ∀ᶠ a in (L : Filter ℕ), M.rep (x a) j ≠ 0

theorem exists_sampleLocus (hu : Tendsto u (L : Filter ℕ) atTop) (hj : ∀ᶠ a in (L : Filter ℕ), M.rep (x a) j ≠ 0) :
    Nonempty (M.SampleLocus L u j x) := by
  classical
  letI := M.noetherian
  obtain ⟨N⟩ := Locus.exists_maximalSystem hu (M.chart j ∘ x)
  have ha (a : ℕ) : ∃ Y, x a ∈ M.chartCut j (N.equations a) →
      Y ∈ maximalMembers (inside (M.chartCut j (N.equations a))) ∧ M.pointsOf x a ≤ Y := by
    by_cases h : x a ∈ M.chartCut j (N.equations a)
    · have ht : M.pointsOf x a ∈ inside (M.chartCut j (N.equations a)) := singleton_subset_iff.mpr h
      obtain ⟨Y,hy,hz⟩ := exists_maximal_inside (M.isClosed_chartCut j _) ht
      exact ⟨Y,fun _ => ⟨hy,hz⟩⟩
    exact ⟨whole X,fun hh => (h hh).elim⟩
  choose Y hY using ha
  have ht := N.zero_equations.mono fun a ha => hY a (fun _ => ha)
  exact ⟨⟨⟨N,Y,ht.mono fun _ h => h.1,ht.mono fun _ h => h.2⟩,hj⟩⟩

namespace SampleLocus

variable {M} (A : M.SampleLocus L u j x) (hu : Tendsto u (L : Filter ℕ) atTop)
    (hm : M.StableOverAlgebraics)

omit [IrreducibleSpace X] in
theorem member : ∀ᶠ a in (L : Filter ℕ), x a ∈ (A.Y a : Set X) :=
  A.contains.mono fun _ h => h (mem_singleton _)

omit [IrreducibleSpace X] in
theorem budget : ∀ᶠ a in (L : Filter ℕ), A.Y a ∈ M.chartBounded (u a) := by
  filter_upwards [A.component,A.member,A.valid,eventually_all.mpr (fun i => (A.N.system.low i).eventually_tests)]
    with a hc hx hj ht
  refine ⟨j,_,⟨x a,hx,hj⟩,?_,hc⟩
  intro q hq
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hq
  exact ht i

include hu hm in
theorem prime_eq : ∀ᶠ a in (L : Filter ℕ), (A.N.prime a).asIdeal = M.chartIdeal j (A.Y a : Set X) :=
  A.toBaseLocus.prime_ideal_eq_of_mem (A.valid.mono fun _ h => ⟨mem_singleton _,h⟩) hu hm

include hu hm in
theorem eq_of_avoids {Z : ℕ → Subvariety X} (hk : Subpower L k u)
    (hz : ∀ᶠ a in (L : Filter ℕ), Z a ∈ M.chartBounded (k a)) (hx : M.AvoidsTests L u j Z x) :
    ∀ᶠ a in (L : Filter ℕ), A.Y a = Z a := by
  let E := fun a => M.chartRelations (Z a) j ((k a+1)^2)
  have he : LowHeightList L u E := lowHeightList_of_tests hu ((hk.add hu (subpower_const hu 1)).pow 2)
    (.of_forall fun a p hp => (M.mem_chartRelations.mp hp).1)
  have hc : ∀ᶠ a in (L : Filter ℕ), Z a ∈ maximalMembers (inside (M.chartCut j (E a))) := by
    filter_upwards [hz,hx.mem] with a hz hx
    exact M.component_chartRelations hz hx.1 hx.2
  filter_upwards [A.prime_eq hu hm,hx.prime_eq A.N hu hm he hc,A.member,hx.mem] with a h₁ h₂ ha hb
  have h (U V : Subvariety X) (hU : x a ∈ (U : Set X))
      (hi : M.chartIdeal j (V : Set X) ≤ M.chartIdeal j (U : Set X)) : U ≤ V :=
    M.subset_closed_of_near V.isClosed hU ⟨j,hb.2,univ,univ_mem,fun y hy _ hY =>
      M.mem_of_chartIdeal hy fun p hp => (M.mem_chartIdeal _ _ _).mp (hi hp) y hY hy⟩
  exact le_antisymm (h _ _ ha (h₂.symm.trans h₁).le) (h _ _ hb.1 (h₁.symm.trans h₂).le)

include hu hm in
theorem subset_fixed {D : Set X} (hd : Chow.DefinedOverAlgebraics M.chow D)
    (hx : ∀ᶠ a in (L : Filter ℕ), x a ∈ D) : ∀ᶠ a in (L : Filter ℕ), (A.Y a : Set X) ⊆ D := by
  have hc := M.isClosed_of_described (Chow.described_of_definedOverAlgebraics (M.coordinates_pos (x 0)) hd)
  obtain ⟨E,hE,he⟩ := hd
  change Finset (MvPolynomial (Fin n) ℂ) at E
  have hv (q) (hq : q ∈ E) : ∀ᶠ a in (L : Filter ℕ), q ∈ M.chartIdeal j (A.Y a : Set X) := by
    obtain ⟨d,hq'⟩ := (hE q hq).1
    have ht : ∀ᶠ a in (L : Filter ℕ), q ∈ (A.N.prime a).asIdeal :=
      (A.N.low_iff hu (lowHeight_const hu (hE q hq).2)).mpr (by
        filter_upwards [hx,A.valid] with a ha hj
        exact (M.chart_zero_homogeneous hq' hj).mpr ((he.subset ha).2 q hq))
    filter_upwards [A.prime_eq hu hm,ht] with a ha ht
    exact ha ▸ ht
  filter_upwards [(eventually_all_finset E).mpr hv,A.member,A.valid] with a ha ht hj
  apply M.subset_closed_of_near hc ht
  refine ⟨j,hj,univ,univ_mem,fun y hy _ hY => he.symm.subset ⟨mem_univ _,fun q hq => ?_⟩⟩
  obtain ⟨d,hq'⟩ := (hE q hq).1
  exact (M.chart_zero_homogeneous hq' hy).mp ((M.mem_chartIdeal _ _ _).mp (ha q hq) _ hY hy)

end SampleLocus
end
end ZilberPink.Coordinates.ProjectiveModel
