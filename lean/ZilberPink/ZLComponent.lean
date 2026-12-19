import ZilberPink.ZLAmbient
import ZilberPink.GenericFilter

/-!
# The implicit germ belongs to the chosen irreducible component

A separator for each other component defines a nonzero
holomorphic germ in implicit coordinates. Outside the union
of their zeros, only the chosen component remains.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation TopologicalSpace
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {j : Fin n} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ}
    {Z : ℕ → Subvariety X} {x : ℕ → X} (B : BaseLocus (M := M) L u j Z x)

theorem BaseLocus.component_germ_of_mem
    (hmemb : ∀ᶠ a in (L : Filter ℕ), x a ∈ (Z a : Set X) ∧ M.rep (x a) j ≠ 0)
    (hu : Tendsto u (L : Filter ℕ) atTop) (hM : M.StableOverAlgebraics) :
    ∀ᶠ a in (L : Filter ℕ), ∀ q ∈ M.chartIdeal j (B.Y a : Set X),
      ∀ᶠ w in 𝓝 (M.chart j (x a)), (∀ i ∈ B.N.s, eval w (B.N.p a i) = 0) → eval w q = 0 := by
  classical
  letI := M.noetherian
  filter_upwards [hmemb,B.contains,B.component,B.ambient_of_mem hM hmemb hu,B.N.lands,B.N.system.zero] with a hx hle hc ha hl h₀ q hq
  let C := B.N.chart a
  let H := M.chartCut j (B.N.equations a)
  let D := maximalMembers (inside H)
  let G := ComplexGerms.generic (0 : Vec (Locus.dimension B.N.s))
  have hH : IsClosed H := M.isClosed_chartCut _ _
  have ht : Tendsto C.c (𝓝 0) (𝓝 (M.chart j (x a))) := by
    have he := C.analytic.continuousAt.tendsto
    rw [C.center] at he
    exact he
  have hb : Tendsto C.q (𝓝 (M.chart j (x a))) (𝓝 0) := C.zero ▸ C.back.continuousAt.tendsto
  have hrec : ∀ᶠ w in 𝓝 (M.chart j (x a)),
      (∀ i ∈ B.N.s, eval w (B.N.p a i) = 0) → C.c (C.q w) = w := by
    filter_upwards [C.recovers] with w hw hv
    exact hw (fun i hi => sub_eq_zero.mpr ((hv i hi).trans (h₀ i hi).symm))
  have lift (p : JetRing n) (hp : ∀ᶠ t in 𝓝 0, eval (C.c t) p = 0) :
      ∀ᶠ w in 𝓝 (M.chart j (x a)), (∀ i ∈ B.N.s, eval w (B.N.p a i) = 0) → eval w p = 0 := by
    filter_upwards [hb.eventually hp,hrec] with w hw hr hv
    rwa [hr hv] at hw
  have han (p : JetRing n) : AnalyticAt ℂ (fun t => eval (C.c t) p) 0 :=
    AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp C.analytic) p
  have avoid (Y) (hY : Y ∈ D) : ∀ᶠ t in G, C.c t ∈ M.affinePiece j Y → Y = B.Y a := by
    by_cases he : Y = B.Y a
    · exact .of_forall fun _ _ => he
    have hn : ¬ (B.Y a : Set X) ⊆ (Y : Set X) :=
      fun hh => hc.2 Y hY.1 (lt_of_le_of_ne hh (Ne.symm he))
    obtain ⟨p,hp,hp'⟩ := M.exists_chart_separator ⟨x a,hle hx.1,hx.2⟩ Y.isClosed hn
    have hv : ∃ᶠ t in 𝓝 0, eval (C.c t) p ≠ 0 := by
      apply not_eventually.mp
      intro hz
      apply hp
      apply (M.mem_chartIdeal _ _ _).mpr
      refine M.subset_closed_of_near (M.isClosed_chart_equation j p) (hle hx.1)
        ⟨j,hx.2,_,lift p hz,fun y hy hw hy' _ => ?_⟩
      exact hw ((B.N.equations_iff a _).mp (hc.1 hy' hy))
    refine ⟨_,han p,hv,.of_forall fun t hne hm => ?_⟩
    obtain ⟨y,hy,hj,heq⟩ := hm
    exact (hne (heq ▸ hp' y hy hj)).elim
  have hd : D.Finite := finite_maximalMembers_inside hH
  have hw := (eventually_all_finset hd.toFinset).mpr (fun Y hy => avoid Y (hd.mem_toFinset.mp hy))
  have hz : ∀ᶠ t in G, eval (C.c t) q = 0 := by
    filter_upwards [hw,(ht.eventually ha).filter_mono ComplexGerms.generic_le_nhds,
      hl.filter_mono ComplexGerms.generic_le_nhds] with t hw ht hl
    obtain ⟨y,_,hy,he⟩ := ht ((B.N.equations_iff a _).mp hl)
    have hmem : y ∈ H := fun _ => he.symm ▸ hl
    let W : Subvariety X := ⟨closure {y},isIrreducible_singleton.closure,isClosed_closure⟩
    obtain ⟨Y,hY,hh⟩ := exists_maximal_inside (Z := W) hH (closure_minimal (singleton_subset_iff.mpr hmem) hH)
    have hy' : y ∈ (Y : Set X) := hh (subset_closure (mem_singleton y))
    rw [hw Y (hd.mem_toFinset.mpr hY) ⟨y,hy',hy,he⟩] at hy'
    exact he ▸ (M.mem_chartIdeal _ _ _).mp hq y hy' hy
  apply lift q
  by_contra hn
  have hv : ∀ᶠ t in G, eval (C.c t) q ≠ 0 :=
    ⟨_,han q,not_eventually.mp hn,.of_forall fun _ h => h⟩
  obtain ⟨_,he,he'⟩ := (hz.and hv).exists
  exact he' he

theorem BaseLocus.component_germ (h : M.BaseSamples L u g j Z x)
    (hu : Tendsto u (L : Filter ℕ) atTop) (hM : M.StableOverAlgebraics) :
    ∀ᶠ a in (L : Filter ℕ), ∀ q ∈ M.chartIdeal j (B.Y a : Set X),
      ∀ᶠ w in 𝓝 (M.chart j (x a)), (∀ i ∈ B.N.s, eval w (B.N.p a i) = 0) → eval w q = 0 :=
  B.component_germ_of_mem h.mem hu hM

end
end ZilberPink.Coordinates.ProjectiveModel
