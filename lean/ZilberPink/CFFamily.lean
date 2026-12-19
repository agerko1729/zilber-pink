import ZilberPink.CFModel
import ZilberPink.ProjectiveDensity

/-!
# Closed families of polynomial equations

The coefficients realizing a specified closed subset may be arbitrary
complex numbers. Allowing the coefficients to vary gives a closed
incidence locus. When the base is stable over the algebraic numbers,
the incidence is invariant under simultaneous conjugation.
-/

namespace ZilberPink.Coordinates.ModelObj

open Set MvPolynomial ProjectiveModel

variable (B : ModelObj) {A : Set B.X}

private theorem finite_chart_equations (hA : IsClosed A) :
    ∃ F : Finset (MvPolynomial (Fin B.n) ℂ), ∀ x : B.X, x ∈ A ↔
      ∀ j, B.M.rep x j ≠ 0 → ∀ p ∈ F, eval (B.M.chart j x) p = 0 := by
  obtain ⟨K, hK, rfl⟩ := (B.M.closed_iff A).mp hA
  obtain ⟨E, hE⟩ := hK.1
  have hf : (Ideal.span E).FG := IsNoetherian.noetherian _
  obtain ⟨F, hFE, hF⟩ := (Submodule.fg_span_iff_fg_span_finset_subset E).mp hf
  refine ⟨F, fun x => ⟨fun hx j hj p hp => ?_, fun hx => ?_⟩⟩
  · have h := (B.M.cone_chart hj hK).mp hx
    rw [hE] at h
    exact h p (hFE hp)
  · obtain ⟨j, hj⟩ : ∃ j, B.M.rep x j ≠ 0 := by
      by_contra! h
      exact B.M.nonzero x (funext h)
    apply (B.M.cone_chart hj hK).mpr
    rw [hE]
    have hker : E ⊆ RingHom.ker (eval (B.M.chart j x)) := by
      rw [← Submodule.span_le, hF, Submodule.span_le]
      exact hx j hj
    exact hker

private abbrev Entries (F : Finset (MvPolynomial (Fin B.n) ℂ)) :=
  Σ p : F, ↥p.val.support

variable {F : Finset (MvPolynomial (Fin B.n) ℂ)} (P : CoefficientModel (Entries B F))

private noncomputable def equation (j : Fin B.n) (p : F) :
    MvPolynomial (Fin (P.D.n * B.n)) ℂ :=
  ∑ e : p.val.support, MvPolynomial.X (Segre.index (P.index ⟨p,e⟩) j) *
    ∏ i ∈ e.val.support, MvPolynomial.X (Segre.index P.one i) ^ e.val i

private theorem equation_map (σ : ArithmeticAut) (v : Vec (P.D.n * B.n)) (j : Fin B.n) (p : F) :
    eval (σ ∘ v) (equation B P j p) = σ (eval v (equation B P j p)) := by
  simp only [equation, map_sum, map_prod, map_mul, map_pow, eval_X, Function.comp_apply]

private theorem equation_eval (u : P.D.M.Product B.M) {j : Fin B.n}
    (hj : B.M.rep u.snd j ≠ 0) (p : F)
    (hp : ∀ e : p.val.support, P.D.M.rep u.fst (P.index ⟨p,e⟩) = p.val.coeff e.val) :
    eval ((P.D.M.segre B.M).chart (Segre.index P.one j) u) (equation B P j p) =
      eval (B.M.chart j u.snd) p.val := by
  simp only [equation, map_sum, map_mul, map_prod, map_pow, eval_X,
    segre_chart, Segre.tensor_index, chart, P.rep_one, div_one, div_self hj, mul_one,
    one_mul, hp]
  rw [eval_eq]
  exact Finset.sum_coe_sort p.val.support
    (fun e => p.val.coeff e * ∏ i ∈ e.support, B.M.chart j u.snd i ^ e i)

private def incidence : Set (P.D.M.Product B.M) :=
  {u | ∀ (j : Fin B.n) (p : F), (P.D.M.segre B.M).rep u (Segre.index P.one j) ≠ 0 →
    eval ((P.D.M.segre B.M).chart (Segre.index P.one j) u) (equation B P j p) = 0}

private theorem incidence_closed : IsClosed (incidence B P) := by
  simp only [incidence, setOf_forall]
  exact isClosed_iInter fun j => isClosed_iInter fun p =>
    (P.D.M.segre B.M).isClosed_chart_equation (Segre.index P.one j) (equation B P j p)

private theorem incidence_of_act (hB : B.M.StableOverAlgebraics) (σ : ArithmeticAut)
    (t : P.D.X) (x : B.X) (h : ⟨P.stable.act σ t, hB.act σ x⟩ ∈ incidence B P) :
    ⟨t,x⟩ ∈ incidence B P := by
  let H := P.D.M.stableOverAlgebraics_segre B.M P.stable hB
  have h' : H.act σ ⟨t,x⟩ ∈ incidence B P := by
    rw [act_segre]
    exact h
  intro j p hj
  obtain ⟨hne, he⟩ := H.chart_act σ hj
  have hz := h' j p hne
  rw [he, equation_map] at hz
  exact σ.injective (hz.trans (map_zero σ).symm)

/-- Every closed input occurs as one fiber of a closed family with
an arithmetic parameter space. -/
theorem exists_coefficient_family (hA : IsClosed A) :
    ∃ (D : ModelObj) (R : D.X → Set B.X) (b : D.X) (hD : D.M.StableOverAlgebraics),
      R b = A ∧ IsClosed {u : D.M.Product B.M | u.snd ∈ R u.fst} ∧
      ∀ (hB : B.M.StableOverAlgebraics) (σ : ArithmeticAut) (t : D.X),
        hB.act σ '' R t = R (hD.act σ t) := by
  obtain ⟨F, hF⟩ := B.finite_chart_equations hA
  let P := CoefficientModel.ofFinite (Entries B F)
  obtain ⟨b, hb⟩ := P.surj (fun e => e.1.val.coeff e.2.val)
  let R (t : P.D.X) : Set B.X := {x | ⟨t,x⟩ ∈ incidence B P}
  refine ⟨P.D, R, b, P.stable, ?_, B.incidence_closed P, fun hB σ t => ?_⟩
  · ext x
    rw [hF]
    let u : P.D.M.Product B.M := ⟨b,x⟩
    have hne (j : Fin B.n) : (P.D.M.segre B.M).rep u (Segre.index P.one j) = B.M.rep x j := by
      rw [segre_rep_index, P.rep_one, one_mul]
    have he (j : Fin B.n) (hj : B.M.rep x j ≠ 0) (p : F) :=
      B.equation_eval P u hj p (fun e => hb ⟨p,e⟩)
    change u ∈ incidence B P ↔ _
    constructor
    · intro h j hj p hp
      exact (he j hj ⟨p,hp⟩).symm.trans (h j ⟨p,hp⟩ (by rwa [hne]))
    · intro h j p hj
      rw [hne] at hj
      exact (he j hj p).trans (h j hj p.val p.property)
  · apply Subset.antisymm
    · rintro _ ⟨x, hx, rfl⟩
      apply B.incidence_of_act P hB σ.symm
      simpa only [StableOverAlgebraics.act_symm, Homeomorph.symm_apply_apply] using
        (show ⟨t,x⟩ ∈ incidence B P from hx)
    · intro y hy
      obtain ⟨x, rfl⟩ := (hB.act σ).surjective y
      exact ⟨x, B.incidence_of_act P hB σ t x hy, rfl⟩

end ZilberPink.Coordinates.ModelObj
