import ZilberPink.ChosenModel

/-!
# Chart change and composition of regular maps

On any prescribed source chart the target coordinates are
locally ratios of polynomials with nonvanishing denominators.
Such formulas compose on a common Zariski open neighborhood.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set MvPolynomial

variable {X Y Z : Type} {n m l : ℕ}

private def Ratios (U : Set X) (u : X → Vec n) (v : X → Vec m) : Prop :=
  ∀ i, ∃ P D : MvPolynomial (Fin n) ℂ, ∀ x ∈ U, eval (u x) D ≠ 0 ∧ v x i = eval (u x) P / eval (u x) D

private theorem Ratios.comp {U : Set X} {u : X → Vec n} {v : X → Vec m} {w : X → Vec l}
    (hv : Ratios U u v) (hw : Ratios U v w) : Ratios U u w := by
  intro i
  obtain ⟨p, q, he⟩ := hw i
  obtain ⟨P, D, hp⟩ := ratio_of_polynomial U u v hv p
  obtain ⟨Q, E, hq⟩ := ratio_of_polynomial U u v hv q
  refine ⟨P * E, D * Q, fun x hx => ?_⟩
  obtain ⟨hD, hP⟩ := hp x hx
  obtain ⟨hE, hQ⟩ := hq x hx
  obtain ⟨hn, h⟩ := he x hx
  have hQ' : eval (u x) Q ≠ 0 := fun he => hn (by rw [hQ, he, zero_div])
  rw [map_mul, map_mul, h, hP, hQ]
  exact ⟨mul_ne_zero hD hQ', by field_simp⟩

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  (M : ProjectiveModel X n) (N : ProjectiveModel Y m)

theorem isOpen_chartDomain (i : Fin n) : IsOpen {x | M.rep x i ≠ 0} := by
  have h : IsClosed {x | M.rep x i = 0} := by simpa using M.isClosed_chart_equation i 1
  exact h.isOpen_compl

theorem regular_id : M.RegularInCharts M id := by
  intro x
  obtain ⟨i, hi⟩ : ∃ i, M.rep x i ≠ 0 := by
    by_contra! h
    exact M.nonzero x (funext h)
  refine ⟨_, i, i, MvPolynomial.X, fun _ => 1, M.isOpen_chartDomain i, hi, ?_⟩
  exact fun y hy => ⟨hy, hy, fun _ => by simp⟩

theorem regular_const (y : Y) : M.RegularInCharts N (fun _ => y) := by
  intro x
  obtain ⟨U, i, _, _, _, ho, hx, h⟩ := M.regular_id x
  obtain ⟨j, hj⟩ : ∃ j, N.rep y j ≠ 0 := by
    by_contra! h
    exact N.nonzero y (funext h)
  refine ⟨U, i, j, fun k => C (N.chart j y k), fun _ => 1, ho, hx, ?_⟩
  exact fun z hz => ⟨(h z hz).1, hj, fun _ => by simp⟩

variable {M N} {K : ProjectiveModel Z l} {f : X → Y} {g : Y → Z}

theorem RegularInCharts.source_chart (hf : M.RegularInCharts N f) {i : Fin n} {x : X}
    (hi : M.rep x i ≠ 0) :
    ∃ (U : Set X) (j : Fin m) (P D : Fin m → MvPolynomial (Fin n) ℂ),
      IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, M.rep y i ≠ 0 ∧ N.rep (f y) j ≠ 0 ∧ ∀ k,
        eval (M.chart i y) (D k) ≠ 0 ∧ N.chart j (f y) k = eval (M.chart i y) (P k) / eval (M.chart i y) (D k) := by
  obtain ⟨W, i', j, P, D, ho, hx, h⟩ := hf x
  let U := W ∩ {y | M.rep y i ≠ 0}
  have hu : Ratios U (M.chart i) (M.chart i') := by
    intro k
    refine ⟨MvPolynomial.X k, MvPolynomial.X i', fun y hy => ?_⟩
    rw [eval_X, eval_X]
    exact ⟨div_ne_zero (h y hy.1).1 hy.2, (div_div_div_cancel_right₀ hy.2 _ _).symm⟩
  have hv : Ratios U (M.chart i') (N.chart j ∘ f) :=
    fun k => ⟨P k, D k, fun y hy => (h y hy.1).2.2 k⟩
  choose P' D' he using hu.comp hv
  exact ⟨U, j, P', D', ho.inter (M.isOpen_chartDomain i), ⟨hx, hi⟩,
    fun y hy => ⟨hy.2, (h y hy.1).2.1, fun k => he k y hy⟩⟩

theorem RegularInCharts.comp (hg : N.RegularInCharts K g) (hf : M.RegularInCharts N f) :
    M.RegularInCharts K (g ∘ f) := by
  intro x
  obtain ⟨U, i, j, P, D, ho, hx, h⟩ := hf x
  obtain ⟨V, k, Q, E, ho', hx', h'⟩ := hg.source_chart (h x hx).2.1
  let W := U ∩ f ⁻¹' V
  have hu : Ratios W (M.chart i) (N.chart j ∘ f) :=
    fun s => ⟨P s, D s, fun y hy => (h y hy.1).2.2 s⟩
  have hv : Ratios W (N.chart j ∘ f) (K.chart k ∘ g ∘ f) :=
    fun s => ⟨Q s, E s, fun _ hy => (h' _ hy.2).2.2 s⟩
  choose F B he using hu.comp hv
  exact ⟨W, i, k, F, B, ho.inter (ho'.preimage hf.continuous), ⟨hx, hx'⟩,
    fun y hy => ⟨(h y hy.1).1, (h' _ hy.2).2.1, fun s => he s y hy⟩⟩

end ZilberPink.Coordinates.ProjectiveModel
