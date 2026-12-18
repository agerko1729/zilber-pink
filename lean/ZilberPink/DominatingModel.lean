import ZilberPink.PlotEquations
import ZilberPink.SmoothCover

/-!
# Analytic covers of images of smooth models

A map given locally by polynomial coordinate ratios takes plots to
plots. Composing the plots of a connected analytic cover with such
a map preserves every directed overlap. This gives a cover of the
image even at singular points. The existence of a smooth connected
model mapping onto a given subvariety remains a geometric input.
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {m n : ℕ}

namespace ProjectiveModel

variable (N : ProjectiveModel Y m) (M : ProjectiveModel X n) (f : Y → X)

/-- Images of germs of holomorphic plots are holomorphic plots. -/
def PreservesPlots : Prop :=
  ∀ {d : ℕ} {g : Vec d → Y}, N.Plot g → M.Plot (f ∘ g)

/-- Local holomorphic formulas for the target affine coordinates. -/
def HolomorphicInCharts : Prop :=
  ∀ y, ∃ (i : Fin m) (j : Fin n) (F : Vec m → Vec n),
    N.rep y i ≠ 0 ∧ AnalyticAt ℂ F (N.chart i y) ∧
      N.Near y (fun z => M.rep (f z) j ≠ 0 ∧ M.chart j (f z) = F (N.chart i z))

/-- Each target coordinate is a ratio of polynomials in source affine
coordinates on a Zariski open neighborhood. The denominators there
are nonzero. -/
def RegularInCharts : Prop :=
  ∀ y, ∃ (U : Set Y) (i : Fin m) (j : Fin n) (P D : Fin n → MvPolynomial (Fin m) ℂ),
    IsOpen U ∧ y ∈ U ∧ ∀ z ∈ U, N.rep z i ≠ 0 ∧ M.rep (f z) j ≠ 0 ∧ ∀ k,
      MvPolynomial.eval (N.chart i z) (D k) ≠ 0 ∧ M.chart j (f z) k =
        MvPolynomial.eval (N.chart i z) (P k) / MvPolynomial.eval (N.chart i z) (D k)

/-- Zariski open neighborhoods are classical neighborhoods. -/
theorem near_of_isOpen {U : Set Y} (ho : IsOpen U) {y : Y} (hy : y ∈ U) : N.Near y (· ∈ U) := by
  obtain ⟨i, hi⟩ : ∃ i, N.rep y i ≠ 0 := by
    by_contra! h
    exact N.nonzero y (funext h)
  obtain ⟨C, hC, he⟩ := (N.closed_iff Uᶜ).mp ho.isClosed_compl
  have hh (z : Y) (hz : N.rep z i ≠ 0) : z ∉ U ↔ N.chart i z ∈ C := by
    change z ∈ Uᶜ ↔ _
    rw [he, mem_preimage, N.cone_chart hz hC]
  have hc : N.chart i y ∈ Cᶜ := fun h => (hh y hi).mpr h hy
  exact ⟨i, hi, Cᶜ, hC.isClosed.isOpen_compl.mem_nhds hc,
    fun z hz h => by_contra fun he => h ((hh z hz).mp he)⟩

variable {N M f}

theorem RegularInCharts.holomorphicInCharts (hf : N.RegularInCharts M f) :
    N.HolomorphicInCharts M f := by
  intro y
  obtain ⟨U, i, j, P, D, ho, hy, he⟩ := hf y
  let F : Vec m → Vec n := fun t k => MvPolynomial.eval t (P k) / MvPolynomial.eval t (D k)
  have ha (p : MvPolynomial (Fin m) ℂ) :
      AnalyticAt ℂ (fun t => MvPolynomial.eval t p) (N.chart i y) := by
    have h : AnalyticAt ℂ (fun t : Vec m => t) (N.chart i y) := analyticAt_id
    simpa only [MvPolynomial.aeval_eq_eval] using
      AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp h) p
  refine ⟨i, j, F, (he y hy).1, ?_, ?_⟩
  · exact analyticAt_pi_iff.mpr fun k => (ha (P k)).div (ha (D k)) ((he y hy).2.2 k).1
  · exact (N.near_of_isOpen ho hy).mono fun z hz =>
      ⟨(he z hz).2.1, funext fun k => ((he z hz).2.2 k).2⟩

theorem HolomorphicInCharts.preservesPlots (hf : N.HolomorphicInCharts M f) :
    N.PreservesPlots M f := by
  intro d g hg
  obtain ⟨i, j, F, hi, ha, hn⟩ := hf (g 0)
  have he := hg.eventually_of_near hn
  refine ⟨j, he.mono fun _ h => h.1, ?_⟩
  apply (ha.comp_of_eq (hg.analytic_chart hi) rfl).congr
  exact he.mono fun _ h => h.2.symm

theorem RegularInCharts.preservesPlots (hf : N.RegularInCharts M f) :
    N.PreservesPlots M f :=
  hf.holomorphicInCharts.preservesPlots

end ProjectiveModel

variable {N : ProjectiveModel Y m} {M : ProjectiveModel X n} {f : Y → X}

/-- The same parameter domains and overlap paths give a connected
cover of the image. Injectivity is unnecessary. -/
theorem AnalyticCover.image {A : Set Y} (hA : AnalyticCover N A) (hf : N.PreservesPlots M f) :
    AnalyticCover M (f '' A) := by
  obtain ⟨C, ha⟩ := hA
  let D (i : C.index) : PlotRegion X := ⟨(C.chart i).d, f ∘ (C.chart i).f, (C.chart i).U⟩
  have he : (⋃ i, (D i).f '' (D i).U) = f '' A := by
    calc
      _ = f '' (⋃ i, (C.chart i).f '' (C.chart i).U) := by
        rw [image_iUnion]
        exact iUnion_congr fun i => (image_image f (C.chart i).f (C.chart i).U).symm
      _ = _ := congrArg (f '' ·) C.union_eq
  have hed (i j : C.index) (h : (C.chart i).overlaps (C.chart j)) : (D i).overlaps (D j) := by
    obtain ⟨O, ho, hne, hO⟩ := h
    refine ⟨O, ho, hne, fun t ht => ?_⟩
    obtain ⟨u, hu, heq⟩ := hO t ht
    exact ⟨u, hu, congrArg f heq⟩
  refine ⟨⟨C.index, D, he, fun i j => Relation.ReflTransGen.mono hed (C.connected i j)⟩, ?_⟩
  exact fun i => ⟨(ha i).1, (ha i).2.1, fun t ht => hf ((ha i).2.2 t ht)⟩

theorem analyticCover_range {d : ℕ} (hs : N.SmoothOfDim d) (hc : N.ClassicallyConnected)
    (hf : N.PreservesPlots M f) : AnalyticCover M (range f) := by
  simpa only [image_univ] using (hs.analyticCover hc).image hf

/-- A smooth connected model mapping onto the specified set by local
regular formulas. Neither properness nor birationality is required. -/
structure DominatingModel (M : ProjectiveModel X n) (A : Set X) where
  Y : Type
  [top : TopologicalSpace Y]
  m : ℕ
  N : ProjectiveModel Y m
  d : ℕ
  smooth : N.SmoothOfDim d
  connected : N.ClassicallyConnected
  f : Y → X
  regular : N.RegularInCharts M f
  range_eq : range f = A

attribute [instance] DominatingModel.top

theorem DominatingModel.analyticCover {A : Set X} (D : DominatingModel M A) :
    AnalyticCover M A :=
  D.range_eq ▸ analyticCover_range D.smooth D.connected D.regular.preservesPlots

end ZilberPink.Coordinates
