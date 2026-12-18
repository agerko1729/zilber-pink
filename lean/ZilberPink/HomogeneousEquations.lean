import ZilberPink.DistinctDegrees
import ZilberPink.ProjectiveChow
import ZilberPink.ProjectiveTopology

/-!
# Homogeneous equations for a relative projective closed set

A complex homogeneous equation separates any exterior point from
a closed set. On a fixed list of monomials of the same degree,
vanishing is a linear condition on the coefficient vector. If
these spaces are spanned by vectors with algebraic entries, the
separating equations can be taken over the algebraic numbers.
Hilbert's basis theorem then gives finitely many such equations.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open MvPolynomial Set

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
variable {Z : Set X} {x : X}

/-- Multiplying by a coordinate nonzero at the exterior point
ensures vanishing at scalar zero even if the cone is empty. -/
theorem exists_homogeneous_separator (hZ : IsClosed Z) (hx : x ∉ Z) :
    ∃ (f : MvPolynomial (Fin n) ℂ) (d : ℕ), f.IsHomogeneous d ∧
      (∀ y ∈ Z, eval (M.rep y) f = 0) ∧ eval (M.rep x) f ≠ 0 := by
  obtain ⟨C, ⟨⟨E, he⟩, hs⟩, hz⟩ := (M.closed_iff Z).mp hZ
  obtain ⟨P, hP, hPx⟩ : ∃ P ∈ E, eval (M.rep x) P ≠ 0 := by
    by_contra! h
    apply hx
    rw [hz, he]
    exact h
  obtain ⟨j, hj⟩ : ∃ j, M.rep x j ≠ 0 := by
    by_contra! h
    exact M.nonzero x (funext h)
  let Q := P * MvPolynomial.X j
  have hn : eval (M.rep x) Q ≠ 0 := by
    simpa only [Q, map_mul, eval_X] using mul_ne_zero hPx hj
  obtain ⟨d, hd⟩ : ∃ d, eval (M.rep x) (homogeneousComponent d Q) ≠ 0 := by
    by_contra! h
    apply hn
    simpa only [one_smul] using (Chow.line_eq_zero_iff Q (M.rep x)).mpr h 1
  refine ⟨_, d, homogeneousComponent_isHomogeneous d Q, fun y hy => ?_, hd⟩
  apply (Chow.line_eq_zero_iff Q (M.rep y)).mp _ d
  intro c
  by_cases hc : c = 0
  · simp [Q, hc]
  · have hv := hs (M.rep y) (show y ∈ M.rep ⁻¹' C from hz ▸ hy) c hc
    rw [he] at hv
    simp only [Q, map_mul, hv P hP, zero_mul]

/-- A vector indexed by finitely many monomials represents a polynomial. -/
noncomputable def formOn (S : Finset (Fin n →₀ ℕ)) : (S → ℂ) →ₗ[ℂ] MvPolynomial (Fin n) ℂ where
  toFun v := ∑ e : S, monomial e.val (v e)
  map_add' v u := by simp only [Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c v := by simp only [Pi.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

theorem formOn_coeff (f : MvPolynomial (Fin n) ℂ) :
    formOn f.support (fun e => f.coeff e.val) = f := by
  exact (Finset.sum_coe_sort f.support (fun e => monomial e (f.coeff e))).trans f.as_sum.symm

theorem homogeneous_formOn {S : Finset (Fin n →₀ ℕ)} {d : ℕ}
    (hs : ∀ e ∈ S, e.degree = d) (v : S → ℂ) : (formOn S v).IsHomogeneous d :=
  IsHomogeneous.sum Finset.univ _ d (fun e _ => isHomogeneous_monomial _ (hs e.val e.property))

theorem algebraic_formOn {S : Finset (Fin n →₀ ℕ)} {v : S → ℂ}
    (hv : ∀ e, IsAlgebraic ℚ (v e)) : ∀ e, IsAlgebraic ℚ ((formOn S v).coeff e) := by
  let u : S → algebraicClosure ℚ ℂ := fun e => ⟨v e, mem_algebraicClosure_iff.mpr (hv e)⟩
  have he : map (algebraMap (algebraicClosure ℚ ℂ) ℂ) (∑ e : S, monomial e.val (u e)) =
      formOn S v := by
    rw [map_sum]
    simp only [map_monomial]
    rfl
  rw [← he]
  exact Chow.algebraic_map _

/-- The coefficient vectors whose polynomials vanish on the chosen representatives. -/
noncomputable def vanishingSpace (S : Finset (Fin n →₀ ℕ)) (Z : Set X) : Submodule ℂ (S → ℂ) where
  carrier := {v | ∀ x ∈ Z, eval (M.rep x) (formOn S v) = 0}
  zero_mem' x _ := by simp
  add_mem' hv hu x hx := by rw [map_add, map_add, hv x hx, hu x hx, add_zero]
  smul_mem' c v hv x hx := by rw [map_smul, smul_eval, hv x hx, mul_zero]

/-- A finite subset of the original equations suffices. Choosing
from the original set preserves both homogeneity and the coefficient field. -/
theorem definedOverAlgebraics_of_separates
    (h : ∀ x ∉ Z, ∃ (f : MvPolynomial (Fin n) ℂ) (d : ℕ), f.IsHomogeneous d ∧
      (∀ e, IsAlgebraic ℚ (f.coeff e)) ∧ (∀ y ∈ Z, eval (M.rep y) f = 0) ∧ eval (M.rep x) f ≠ 0) :
    Chow.DefinedOverAlgebraics M.chow Z := by
  let E := {f : MvPolynomial (Fin n) ℂ | (∃ d, f.IsHomogeneous d) ∧
    (∀ e, IsAlgebraic ℚ (f.coeff e)) ∧ ∀ y ∈ Z, eval (M.rep y) f = 0}
  have hf : (Ideal.span E).FG := IsNoetherian.noetherian _
  obtain ⟨F, hFE, hF⟩ := (Submodule.fg_span_iff_fg_span_finset_subset E).mp hf
  refine ⟨F, fun f hf => ⟨(hFE hf).1, (hFE hf).2.1⟩, ?_⟩
  ext x
  constructor
  · exact fun hx => ⟨mem_univ x, fun f hf => (hFE hf).2.2 x hx⟩
  · rintro ⟨_, hx⟩
    by_contra hn
    obtain ⟨f, d, hd, ha, he, hne⟩ := h x hn
    have hker : E ⊆ RingHom.ker (eval (M.rep x)) := by
      rw [← Submodule.span_le, hF, Submodule.span_le]
      exact hx
    exact hne (hker ⟨⟨d, hd⟩, ha, he⟩)

theorem definedOverAlgebraics_of_span (hZ : IsClosed Z)
    (h : ∀ (S : Finset (Fin n →₀ ℕ)) (d : ℕ), (∀ e ∈ S, e.degree = d) →
      Submodule.span ℂ {v | v ∈ M.vanishingSpace S Z ∧ ∀ i, IsAlgebraic ℚ (v i)} =
        M.vanishingSpace S Z) : Chow.DefinedOverAlgebraics M.chow Z := by
  apply M.definedOverAlgebraics_of_separates
  intro x hx
  obtain ⟨f, d, hf, he, hne⟩ := M.exists_homogeneous_separator hZ hx
  have hs (e : Fin n →₀ ℕ) (he : e ∈ f.support) : e.degree = d := by
    by_contra hn
    exact mem_support_iff.mp he (hf.coeff_eq_zero hn)
  have hu : ¬ M.vanishingSpace f.support Z ≤ M.vanishingSpace f.support {x} := by
    intro hle
    have hv : (fun e => f.coeff e.val) ∈ M.vanishingSpace f.support Z := by
      intro y hy
      rw [formOn_coeff]
      exact he y hy
    have hx := hle hv x (mem_singleton x)
    rw [formOn_coeff] at hx
    exact hne hx
  rw [← h f.support d hs, Submodule.span_le] at hu
  obtain ⟨v, ⟨hv, ha⟩, hx⟩ := not_subset.mp hu
  exact ⟨formOn f.support v, d, homogeneous_formOn hs v, algebraic_formOn ha, hv,
    fun he => hx (fun _ hy => (mem_singleton_iff.mp hy).symm ▸ he)⟩

end ZilberPink.Coordinates.ProjectiveModel
