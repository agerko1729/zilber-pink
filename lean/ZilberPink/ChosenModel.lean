import ZilberPink.ChosenAnalytic
import ZilberPink.DominatingModel
import ZilberPink.SingularLocus

/-!
# Testing a chosen period map with a supplied geometric model

Suppose the chosen map factors through a model by a plot-preserving
map with Zariski-dense image and an injection of sets into the
quotient. This suffices to pull back geometric tests on that model.
Identifying its reduced analytic germs with the period-image germs
is a separate issue. In particular, an injection of sets alone
cannot identify singular points.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)

/-- Zariski-closed sets have local analytic equations even at points
where the model itself is singular. -/
theorem chartAnalyticSet_of_isClosed {A : Set X} (h : IsClosed A) : M.ChartAnalyticSet A := by
  obtain ⟨K, hK, rfl⟩ := (M.closed_iff A).mp h
  intro x
  obtain ⟨j, hj⟩ : ∃ j, M.rep x j ≠ 0 := by
    by_contra! he
    exact M.nonzero x (funext he)
  obtain ⟨F, ha, he⟩ := hK.zerosAt (M.chart j x)
  refine ⟨j, hj, F, ha, j, hj, _, he, fun y hy hy' => ?_⟩
  exact ⟨hy, (M.cone_chart hy hK).trans hy'⟩

omit [TopologicalSpace X] in
/-- Polynomial expressions in a tuple of regular fractions are
again regular fractions on the same set. -/
theorem ratio_of_polynomial {I : Type} (U : Set X) (u : X → Vec n) (v : X → I → ℂ)
    (h : ∀ i, ∃ P D : MvPolynomial (Fin n) ℂ, ∀ x ∈ U, MvPolynomial.eval (u x) D ≠ 0 ∧
      v x i = MvPolynomial.eval (u x) P / MvPolynomial.eval (u x) D)
    (p : MvPolynomial I ℂ) :
    ∃ P D : MvPolynomial (Fin n) ℂ, ∀ x ∈ U, MvPolynomial.eval (u x) D ≠ 0 ∧
      MvPolynomial.eval (v x) p = MvPolynomial.eval (u x) P / MvPolynomial.eval (u x) D := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨MvPolynomial.C c, 1, by simp⟩
  | add p q hp hq =>
    obtain ⟨P, D, he⟩ := hp
    obtain ⟨Q, E, hf⟩ := hq
    refine ⟨P * E + D * Q, D * E, fun x hx => ?_⟩
    obtain ⟨hd, hp⟩ := he x hx
    obtain ⟨he', hq⟩ := hf x hx
    simp only [map_mul, map_add, hp, hq]
    exact ⟨mul_ne_zero hd he', div_add_div _ _ hd he'⟩
  | mul_X p i hp =>
    obtain ⟨P, D, he⟩ := hp
    obtain ⟨Q, E, hf⟩ := h i
    refine ⟨P * Q, D * E, fun x hx => ?_⟩
    obtain ⟨hd, hp⟩ := he x hx
    obtain ⟨he', hq⟩ := hf x hx
    simp only [map_mul, MvPolynomial.eval_X, hp, hq]
    exact ⟨mul_ne_zero hd he', div_mul_div_comm _ _ _ _⟩

/-- Algebraic chart formulas suffice for Zariski continuity
also on a noncompact or singular source. -/
theorem RegularInCharts.continuous {Y : Type} [TopologicalSpace Y] {m : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel Y m} {f : X → Y}
    (hf : M.RegularInCharts N f) : Continuous f := by
  apply continuous_iff_isClosed.mpr
  intro A hA
  obtain ⟨K, hK, rfl⟩ := (N.closed_iff A).mp hA
  obtain ⟨E, he⟩ := hK.1
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  obtain ⟨U, i, j, P, D, ho, hu, hh⟩ := hf x
  have hiff (y : X) (hy : y ∈ U) : N.rep (f y) ∈ K ↔
      ∀ p ∈ E, MvPolynomial.eval (N.chart j (f y)) p = 0 := by
    rw [N.cone_chart (hh y hy).2.1 hK, he]
    rfl
  have hn := mt (hiff x hu).mpr hx
  push Not at hn
  obtain ⟨p, hp, hn⟩ := hn
  obtain ⟨Q, B, hq⟩ := ratio_of_polynomial U (M.chart i) (N.chart j ∘ f)
    (fun k => ⟨P k, D k, fun y hy => (hh y hy).2.2 k⟩) p
  have hne : x ∉ {y | M.rep y i ≠ 0 → MvPolynomial.eval (M.chart i y) Q = 0} := by
    intro hz
    apply hn
    simpa only [Function.comp_apply, hz (hh x hu).1, zero_div] using (hq x hu).2
  filter_upwards [ho.mem_nhds hu, (M.isClosed_chart_equation i Q).isOpen_compl.mem_nhds hne]
    with y hy hn hmem
  apply hn
  intro _
  have hz := (hiff y hy).mp hmem p hp
  have hdiv := (hq y hy).2.symm.trans hz
  exact (div_eq_zero_iff.mp hdiv).resolve_right (hq y hy).1

end ZilberPink.Coordinates.ProjectiveModel

namespace ZilberPink.Coordinates.Variation

open Filter Set
open scoped Topology Matrix.Norms.Elementwise

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [IrreducibleSpace X] {n m d r : ℕ} {M : ProjectiveModel X n} (V : Variation M r)
  {z : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup z ≤ Γ)
  (N : ProjectiveModel Y m)

/-- A dense factorization in supplied coordinates. No topology on the
flag quotient or analytic comparison of image germs is assumed. -/
structure ImageFactorization where
  f : X → Y
  ι : Y → FlagQuotient V.label Γ
  injective : Function.Injective ι
  commutes : ∀ x, V.chosenPeriodMap hΓ x = ι (f x)
  dense : DenseRange f
  plots : M.PreservesPlots N f

/-- Local formulas on path-marked frames suffice to verify the
plot condition in a factorization. -/
theorem preservesPlots_of_frame_coordinates {f : X → Y} {ι : Y → FlagQuotient V.label Γ}
    (hc : ∀ x, V.chosenPeriodMap hΓ x = ι (f x))
    (h : ∀ B ∈ V.periodImage (whole X) z, ∃ (j : Fin m) (q : Mat r → Vec m),
      AnalyticAt ℂ q B ∧ ∀ᶠ C in 𝓝 B, ∀ hC : C ∈ V.periodImage (whole X) z, ∀ y,
        flagClass V.label Γ ⟨C, hC.1⟩ = ι y → N.rep y j ≠ 0 ∧ N.chart j y = q C) :
    M.PreservesPlots N f := by
  intro k g hg
  obtain ⟨B, hB, he⟩ := V.chosenPeriodMap_plot_lift hΓ hg
  obtain ⟨hb, _⟩ := he.self_of_nhds
  obtain ⟨j, q, hq, hnear⟩ := h (B 0) hb
  have hn : ∀ᶠ t in 𝓝 0, N.rep (f (g t)) j ≠ 0 ∧ N.chart j (f (g t)) = q (B t) := by
    filter_upwards [he, hB.continuousAt.tendsto.eventually hnear] with t he hn
    obtain ⟨ht, he⟩ := he
    exact hn ht _ (he.symm.trans (hc _))
  exact ⟨j, hn.mono fun _ ht => ht.1, (hq.comp_of_eq hB rfl).congr (hn.mono fun _ ht => ht.2.symm)⟩

namespace ImageFactorization

variable {V hΓ N} (D : V.ImageFactorization hΓ N)

theorem preimage (A : Set Y) : V.chosenPeriodMap hΓ ⁻¹' (D.ι '' A) = D.f ⁻¹' A := by
  ext x
  rw [mem_preimage, D.commutes x, D.injective.mem_set_image, mem_preimage]

theorem plot_analytic {A : Set Y} (hA : N.ChartAnalyticSet A) :
    M.PlotAnalyticSet (V.chosenPeriodMap hΓ ⁻¹' (D.ι '' A)) := by
  rw [D.preimage]
  intro k g hg
  exact hA.plot_analytic (D.plots hg)

theorem isClosed_of_projective (hp : M.Projective) (hs : M.SmoothOfDim d)
    {A : Set Y} (hA : N.ChartAnalyticSet A) :
    IsClosed (V.chosenPeriodMap hΓ ⁻¹' (D.ι '' A)) :=
  ProjectiveModel.PlotAnalyticSet.isClosed_of_projective (D.plot_analytic hA) hp hs

/-- Zariski continuity follows from Chow on the source. -/
theorem continuous (hp : M.Projective) (hs : M.SmoothOfDim d) : Continuous D.f := by
  apply continuous_iff_isClosed.mpr
  intro A hA
  rw [← D.preimage]
  exact D.isClosed_of_projective hp hs (N.chartAnalyticSet_of_isClosed hA)

variable [IrreducibleSpace Y]

/-- No dimension or compactness hypothesis is needed on the image
model. Closedness is for the singular test of that model. -/
theorem isClosed_singular_preimage (hp : M.Projective) (hs : M.SmoothOfDim d) :
    IsClosed (V.chosenPeriodMap hΓ ⁻¹' (D.ι '' N.coordinateSingular)) := by
  rw [D.preimage]
  exact N.isClosed_coordinateSingular.preimage (D.continuous hp hs)

/-- Density ensures that the singular preimage is proper,
also without projectivity of the source. -/
theorem singular_preimage_ne_univ :
    V.chosenPeriodMap hΓ ⁻¹' (D.ι '' N.coordinateSingular) ≠ univ := by
  rw [D.preimage]
  intro h
  have hr : range D.f ⊆ N.coordinateSingular := by
    rintro _ ⟨x, rfl⟩
    change x ∈ D.f ⁻¹' N.coordinateSingular
    rw [h]
    exact mem_univ _
  exact N.closure_coordinateSingular_ne_univ
    (univ_subset_iff.mp (D.dense.closure_range ▸ closure_mono hr))

end ImageFactorization
end ZilberPink.Coordinates.Variation
