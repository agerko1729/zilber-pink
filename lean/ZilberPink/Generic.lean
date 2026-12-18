import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import ZilberPink.Atlas
import ZilberPink.SplitAnalytic

/-!
# Generic point groups on a connected analytic patch

In a fixed marking, assume the torus operators are real analytic in the
parameters. Baire's theorem applied to rational matrix equations gives a
dense locus on which the point group is the smallest rational algebraic
group containing all the tori on the patch. The group rank is maximal
there. The final theorem applies this to any plot of a variation, using
the real analyticity proved in `SplitAnalytic`. These are local results.
They make no identification of generic groups across singular subvarieties.
-/

namespace ZilberPink.Coordinates

open Set Filter
open scoped Topology

variable {d r : ℕ}

/-- Real analyticity of the torus action for each fixed nonzero torus
parameter. No regularity of the individual splitting columns is assumed. -/
def AnalyticTorus (w : ℤ) (a : Fin r → ℤ) (B : Vec d → Mat r) (U : Set (Vec d)) : Prop :=
  ∀ z : ℂ, z ≠ 0 → ∀ i j, AnalyticOnNhd ℝ (fun x => torusOperator w a (B x) z i j) U

/-- A real-analytic function on a connected open set which is nonzero
somewhere is nonzero on a relatively dense open subset. -/
theorem dense_analytic_nonzero {U : Set (Vec d)} (ho : IsOpen U) (hc : IsPreconnected U)
    {f : Vec d → ℂ} (hf : AnalyticOnNhd ℝ f U) (hne : ∃ x ∈ U, f x ≠ 0) :
    IsOpen {x : U | f x ≠ 0} ∧ Dense {x : U | f x ≠ 0} := by
  refine ⟨isOpen_ne_fun hf.continuousOn.restrict continuous_const,
    dense_iff_inter_open.mpr ?_⟩
  intro V hV ⟨v, hv⟩
  by_contra hbad
  have hz : f =ᶠ[𝓝 (v : Vec d)] 0 := by
    have hmem : (v : Vec d) ∈ Subtype.val '' V := ⟨v, hv, rfl⟩
    filter_upwards [(ho.isOpenMap_subtype_val V hV).mem_nhds hmem] with x hx
    obtain ⟨y, hy, rfl⟩ := hx
    by_contra h
    exact hbad ⟨y, hy, h⟩
  obtain ⟨x, hx, hn⟩ := hne
  exact hn (hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc v.property hz hx)

/-- There may be uncountably many torus parameters `Z`. For each test
which fails somewhere, fix one witnessing parameter before taking the
countable intersection. -/
theorem dense_common_vanishing {P Z : Type*} [Countable P] {U : Set (Vec d)}
    (ho : IsOpen U) (hc : IsPreconnected U) (F : P → Z → Vec d → ℂ)
    (hf : ∀ p z, AnalyticOnNhd ℝ (F p z) U) :
    Dense {x : U | ∀ p, (∀ z, F p z x = 0) → ∀ y ∈ U, ∀ z, F p z y = 0} := by
  classical
  haveI : BaireSpace U := ho.baireSpace
  let T : Set P := {p | ∃ z, ∃ x ∈ U, F p z x ≠ 0}
  have hex (p : T) : ∃ z, ∃ x ∈ U, F p.val z x ≠ 0 := p.property
  choose z hz using hex
  let V (p : T) := {x : U | F p.val (z p) x ≠ 0}
  have hV (p : T) : IsOpen (V p) ∧ Dense (V p) :=
    dense_analytic_nonzero ho hc (hf _ _) (hz p)
  have hd := dense_iInter_of_isOpen (fun p => (hV p).1) (fun p => (hV p).2)
  refine hd.mono ?_
  intro x hx p hp y hy t
  by_contra hne
  let q : T := ⟨p, t, y, hy, hne⟩
  exact (mem_iInter.mp hx q) (hp (z q))

/-- At a largest point every other point group in the patch is a subgroup. -/
def LargestPointGroup (w : ℤ) (a : Fin r → ℤ) (B : Vec d → Mat r)
    (U : Set (Vec d)) (x : Vec d) : Prop :=
  ∀ y ∈ U, pointGroup w a (B y) ⊆ pointGroup w a (B x)

variable {w : ℤ} {a : Fin r → ℤ} {B : Vec d → Mat r} {U : Set (Vec d)}

/-- Simultaneous genericity for the countable set of rational matrix
equations gives inclusion of all point groups in the group at `x`. -/
theorem dense_largest_pointGroup (ho : IsOpen U) (hc : IsPreconnected U)
    (hB : ∀ x ∈ U, (B x).det ≠ 0) (ha : AnalyticTorus w a B U) :
    Dense {x : U | LargestPointGroup w a B U x} := by
  let P := MvPolynomial (Fin r × Fin r) ℚ
  haveI : Countable P := AddMonoidAlgebra.coeff_injective.countable
  let F (p : P) (z : {z : ℂ // z ≠ 0}) (x : Vec d) :=
    MvPolynomial.eval₂ (algebraMap ℚ ℂ)
      (fun ij : Fin r × Fin r => torusOperator w a (B x) z ij.1 ij.2) p
  have hf (p : P) (z : {z : ℂ // z ≠ 0}) : AnalyticOnNhd ℝ (F p z) U := by
    let g (x : Vec d) (ij : Fin r × Fin r) := torusOperator w a (B x) z ij.1 ij.2
    have hg (ij : Fin r × Fin r) : AnalyticOnNhd ℝ (fun x => g x ij) U :=
      ha z z.property ij.1 ij.2
    have he := AnalyticOnNhd.aeval_mvPolynomial (f := g) hg p
    simpa only [MvPolynomial.aeval_def] using he
  refine (dense_common_vanishing ho hc F hf).mono ?_
  intro x hx y hy
  have hr := rational_pointGroup w a (B x) (hB x x.property)
  apply pointGroup_le w a (B y) hr
  intro g hg
  obtain ⟨E, heq⟩ := hr.equations
  rw [heq]
  refine ⟨torus_invertible w a (B y) (hB y hy) hg, ?_⟩
  intro p hp
  rw [hodgeTorus_eq_range w a (B y) (hB y hy)] at hg
  obtain ⟨z, rfl⟩ := hg
  refine hx p ?_ y hy z
  intro v
  have h := torus_le_pointGroup w a (B x) (torusOperator_mem w a (B x) (hB x x.property) v.property)
  rw [heq] at h
  exact h.2 p hp

/-- There is a rational group containing all point groups, minimal among
rational groups containing all tori, and attained densely in this marking. -/
theorem exists_generic_pointGroup (ho : IsOpen U) (hc : IsConnected U)
    (hB : ∀ x ∈ U, (B x).det ≠ 0) (ha : AnalyticTorus w a B U) :
    ∃ S : Set (Mat r), RationalGroup S ∧ (∀ y ∈ U, pointGroup w a (B y) ⊆ S) ∧
      (∀ T, RationalGroup T → (∀ y ∈ U, hodgeTorus w a (B y) ⊆ T) → S ⊆ T) ∧
      Dense {x : U | pointGroup w a (B x) = S} := by
  haveI : Nonempty U := hc.nonempty.to_subtype
  have hd := dense_largest_pointGroup ho hc.isPreconnected hB ha
  obtain ⟨x, hx⟩ := hd.nonempty
  refine ⟨pointGroup w a (B x), rational_pointGroup w a _ (hB x x.property), hx, ?_, ?_⟩
  · exact fun T hT ht => pointGroup_le w a _ hT (ht x x.property)
  · refine hd.mono ?_
    intro y hy
    exact Subset.antisymm (hx y y.property) (hy x x.property)

/-- At a largest point, the independent Lie directions at all points are
already available there. This compares the exact rank tests used in §1. -/
theorem group_test_of_largest {x : Vec d} (hx : x ∈ U)
    (h : LargestPointGroup w a B U x) (k : ℕ) :
    independentMod k (lie (pointGroup w a (B x))) {0} ↔
      ∃ y ∈ U, independentMod k (lie (pointGroup w a (B y))) {0} := by
  refine ⟨fun hk => ⟨x, hx, hk⟩, ?_⟩
  rintro ⟨y, hy, T, ht, hi⟩
  refine ⟨T, ?_, hi⟩
  intro i
  obtain ⟨f, hf, hm, hd⟩ := ht i
  exact ⟨f, hf, hm.mono (fun _ hz => h y hy hz), hd⟩

theorem rank_of_largest {x : Vec d} (hx : x ∈ U) (h : LargestPointGroup w a B U x) :
    maxRank r (fun k => independentMod k (lie (pointGroup w a (B x))) {0}) =
      maxRank r (fun k => ∃ y ∈ U, independentMod k (lie (pointGroup w a (B y))) {0}) := by
  exact congrArg (maxRank r) (funext fun k => propext (group_test_of_largest hx h k))

theorem dense_max_group_rank (ho : IsOpen U) (hc : IsPreconnected U)
    (hB : ∀ x ∈ U, (B x).det ≠ 0) (ha : AnalyticTorus w a B U) :
    Dense {x : U | maxRank r (fun k => independentMod k (lie (pointGroup w a (B x))) {0}) =
      maxRank r (fun k => ∃ y ∈ U, independentMod k (lie (pointGroup w a (B y))) {0})} :=
  (dense_largest_pointGroup ho hc hB ha).mono fun x hx => rank_of_largest x.property hx

namespace Variation

variable {X : Type*} [TopologicalSpace X] {n : ℕ}
  {M : ProjectiveModel X n} (V : Variation M r) {i : X} {f : Vec d → X}

/-- Transport the simultaneous rank tests from a fixed marking to the
pointwise markings used by `Variation.groupTest`. -/
theorem groupTest_of_largest (hi : ∀ x ∈ U, f x ∈ V.patch i) (x : U)
    (hx : LargestPointGroup V.weight V.label (V.H i ∘ f) U x) (k : ℕ) :
    V.groupTest (f '' U) k ↔ V.groupTest {f x} k := by
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, ht⟩
    have hy' := (V.chart_group_test (hi y hy) (V.covers (f y)) k).mp ht
    have hx' := (group_test_of_largest x.property hx k).mpr ⟨y, hy, hy'⟩
    exact ⟨f x, rfl, (V.chart_group_test (hi x x.property) (V.covers (f x)) k).mpr hx'⟩
  · rintro ⟨_, rfl, ht⟩
    exact ⟨f x, ⟨x, x.property, rfl⟩, ht⟩

theorem dense_groupTest (ho : IsOpen U) (hc : IsPreconnected U)
    (hi : ∀ x ∈ U, f x ∈ V.patch i) (ha : AnalyticTorus V.weight V.label (V.H i ∘ f) U) :
    Dense {x : U | ∀ k, V.groupTest (f '' U) k ↔ V.groupTest {f x} k} := by
  have hB : ∀ x ∈ U, ((V.H i ∘ f) x).det ≠ 0 := fun x hx =>
    (V.polarized i (f x) (hi x hx)).basis
  exact (dense_largest_pointGroup ho hc hB ha).mono fun x hx => V.groupTest_of_largest hi x hx

/-- On a sufficiently small ball of any holomorphic plot, one rational
group is simultaneously the largest point group and the smallest rational
group containing all torus actions. Its dense locus attains every
group-rank test of the plot image. The analyticity input is deduced from
the variation's polarization and transversality. -/
theorem plot_generic_pointGroup (hf : M.Plot f) (hi : f 0 ∈ V.patch i) :
    ∃ ε > (0 : ℝ), let U := Metric.ball (0 : Vec d) ε
      (∀ t ∈ U, f t ∈ V.patch i) ∧
      ∃ S : Set (Mat r), RationalGroup S ∧
        (∀ t ∈ U, pointGroup V.weight V.label (V.H i (f t)) ⊆ S) ∧
        (∀ T, RationalGroup T → (∀ t ∈ U, hodgeTorus V.weight V.label (V.H i (f t)) ⊆ T) →
          S ⊆ T) ∧
        Dense {x : U | pointGroup V.weight V.label (V.H i (f x)) = S ∧
          ∀ k, V.groupTest (f '' U) k ↔ V.groupTest {f x} k} := by
  obtain ⟨ε, hε, hpatch, hanalytic⟩ := V.exists_ball_torusOperator hf hi
  let U := Metric.ball (0 : Vec d) ε
  have ha : AnalyticTorus V.weight V.label (V.H i ∘ f) U := fun z _ => hanalytic z
  have hB : ∀ x ∈ U, ((V.H i ∘ f) x).det ≠ 0 := fun x hx =>
    (V.polarized i (f x) (hpatch x hx)).basis
  obtain ⟨S, hS, hmax, hmin, hd⟩ := exists_generic_pointGroup Metric.isOpen_ball
    (Metric.isConnected_ball hε) hB ha
  refine ⟨ε, hε, hpatch, S, hS, hmax, hmin, hd.mono ?_⟩
  intro x hx
  refine ⟨hx, V.groupTest_of_largest hpatch x ?_⟩
  intro y hy
  rw [hx]
  exact hmax y hy

end Variation

end ZilberPink.Coordinates
