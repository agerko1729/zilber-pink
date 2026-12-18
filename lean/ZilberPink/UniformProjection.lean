import ZilberPink.UniformLeading
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Sum.Order
import Mathlib.RingTheory.Nullstellensatz

/-!
# Uniform equations for affine projections

Fix the number of variables, the number of equations and their degree bound.
Then the Zariski closure of the projection of their common zero locus is cut
out by polynomials of uniformly bounded total degree. The bound is existential.
-/

noncomputable section

open MvPolynomial
open scoped MonomialOrder

namespace ZilberPink.Elimination

variable {σ τ : Type}

private def Right (d : σ ⊕ τ →₀ ℕ) : Prop := ∀ i : σ, d (Sum.inl i) = 0

private def Eliminates (m : MonomialOrder (σ ⊕ τ)) : Prop :=
  ∀ d e, d ≼[m] e → Right e → Right d

private theorem order_of_linear [Finite σ] [Finite τ] [LinearOrder (σ ⊕ τ)]
    (hs : ∀ (i : σ) (j : τ), Sum.inl i < Sum.inr j) :
    ∃ m : MonomialOrder.{0, 0} (σ ⊕ τ), Eliminates m := by
  refine ⟨MonomialOrder.lex, ?_⟩
  intro d e h he i
  rw [MonomialOrder.lex_le_iff] at h
  rcases h.eq_or_lt with h | h
  · exact toLex.injective h ▸ he i
  · obtain ⟨j, hj, hlt⟩ := Finsupp.Lex.lt_iff.mp h
    cases j with
    | inl k =>
      change d (Sum.inl k) < e (Sum.inl k) at hlt
      exact (Nat.not_lt_zero _ ((he k) ▸ hlt)).elim
    | inr k =>
      exact (hj (Sum.inl i) (hs i k)).trans (he i)

private theorem exists_order (σ τ : Type) [Finite σ] [Finite τ] :
    ∃ m : MonomialOrder.{0, 0} (σ ⊕ τ), Eliminates m := by
  classical
  letI := Fintype.ofFinite σ
  letI := Fintype.ofFinite τ
  letI : LinearOrder σ := LinearOrder.lift' (Fintype.equivFin σ) (Fintype.equivFin σ).injective
  letI : LinearOrder τ := LinearOrder.lift' (Fintype.equivFin τ) (Fintype.equivFin τ).injective
  letI : LinearOrder (σ ⊕ τ) := LinearOrder.lift' toLex toLex.injective
  exact order_of_linear (fun i j => Sum.Lex.inl_lt_inr i j)

private theorem rename_degree_le (q : MvPolynomial τ ℂ) :
    q.totalDegree ≤ (rename (Sum.inr : τ → σ ⊕ τ) q).totalDegree := by
  classical
  apply Finset.sup_le
  intro a ha
  have hb : Finsupp.mapDomain Sum.inr a ∈ (rename (Sum.inr : τ → σ ⊕ τ) q).support := by
    rw [support_rename_of_injective Sum.inr_injective]
    exact Finset.mem_image.mpr ⟨a, ha, rfl⟩
  have he : (Finsupp.mapDomain (Sum.inr : τ → σ ⊕ τ) a).sum (fun _ n => n) =
      a.sum (fun _ n => n) :=
    Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)
  exact he.ge.trans (le_totalDegree hb)

variable {m : MonomialOrder (σ ⊕ τ)}

private theorem right_of_rename (q : MvPolynomial τ ℂ)
    (hn : rename (Sum.inr : τ → σ ⊕ τ) q ≠ 0) : Right (m.degree (rename Sum.inr q)) := by
  intro i
  by_contra hi
  have hv := (mem_vars_iff_mem_support (Sum.inl i)).mpr
    ⟨_, m.degree_mem_support hn, Finsupp.mem_support_iff.mpr hi⟩
  obtain ⟨j, _, he⟩ := mem_vars_rename Sum.inr q hv
  cases he

private theorem rename_of_right (hm : Eliminates m) (p : MvPolynomial (σ ⊕ τ) ℂ)
    (hp : Right (m.degree p)) : ∃ q, rename Sum.inr q = p := by
  apply exists_rename_eq_of_vars_subset_range p _ Sum.inr_injective
  rintro (i | j) hv
  · obtain ⟨a, ha, hi⟩ := (mem_vars_iff_mem_support (Sum.inl i)).mp hv
    exact (Finsupp.mem_support_iff.mp hi (hm a _ (m.le_degree ha) hp i)).elim
  · exact ⟨j, rfl⟩

private theorem bounded_separator (hm : Eliminates m) {J : Ideal (MvPolynomial (σ ⊕ τ) ℂ)}
    {N : ℕ} (hN : LeadsBounded m J N) (x : σ ⊕ τ → ℂ)
    (p : MvPolynomial (σ ⊕ τ) ℂ) (hp : p ∈ J) (hr : Right (m.degree p)) (hx : eval x p ≠ 0) :
    ∃ q : MvPolynomial τ ℂ, q.totalDegree ≤ N ∧ rename Sum.inr q ∈ J ∧
      eval (x ∘ Sum.inr) q ≠ 0 := by
  obtain ⟨b, hb, hb0, hbN, hle⟩ := hN p hp (fun he => hx (by rw [he, map_zero]))
  by_cases he : eval x b = 0
  · have hne : eval x (m.sPolynomial p b) ≠ 0 := by
      rw [sPolynomial_of_dvd m hle, map_sub, map_mul, map_mul, eval_C, he, mul_zero, sub_zero]
      exact mul_ne_zero (m.leadingCoeff_ne_zero_iff.mpr hb0) hx
    have hlt := sPolynomial_lt m hle (fun hz => hne (by rw [hz, map_zero]))
    exact bounded_separator hm hN x (m.sPolynomial p b) (sPolynomial_mem m hp hb)
      (hm _ _ hlt.le hr) hne
  · have hbr : Right (m.degree b) := hm _ _ (m.toSyn_monotone hle) hr
    obtain ⟨q, rfl⟩ := rename_of_right hm b hbr
    exact ⟨q, (rename_degree_le q).trans hbN, hb, by rwa [eval_rename] at he⟩
termination_by WellFounded.wrap m.wf.wf (m.toSyn (m.degree p))
decreasing_by exact hlt

/-- A point separated from a projected affine algebraic set by any polynomial
is separated by one of bounded degree, uniformly in the input coefficients. -/
theorem uniform_projection (σ τ ι : Type) [Finite σ] [Finite τ] [Finite ι] (b : ℕ) :
    ∃ N : ℕ, ∀ (f : ι → MvPolynomial (σ ⊕ τ) ℂ), (∀ i, (f i).totalDegree ≤ b) →
      ∀ (p : MvPolynomial τ ℂ) (y : τ → ℂ),
        (∀ x : σ ⊕ τ → ℂ, (∀ i, eval x (f i) = 0) → eval (x ∘ Sum.inr) p = 0) →
        eval y p ≠ 0 → ∃ q : MvPolynomial τ ℂ, q.totalDegree ≤ N ∧
          (∀ x : σ ⊕ τ → ℂ, (∀ i, eval x (f i) = 0) → eval (x ∘ Sum.inr) q = 0) ∧
          eval y q ≠ 0 := by
  obtain ⟨m, hm⟩ := exists_order σ τ
  obtain ⟨N, hN⟩ := uniform_leading m ι b
  refine ⟨N, ?_⟩
  intro f hf p y hp hy
  let J := Ideal.span (Set.range f)
  have hz (x : σ ⊕ τ → ℂ) : x ∈ zeroLocus ℂ J ↔ ∀ i, eval x (f i) = 0 := by
    rw [show J = Ideal.span (Set.range f) from rfl, zeroLocus_span]
    exact ⟨fun h i => h _ ⟨i, rfl⟩, fun h _ ⟨i, he⟩ => he ▸ h i⟩
  have hrad : rename Sum.inr p ∈ J.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ) J]
    intro x hx
    change eval x (rename Sum.inr p) = 0
    rw [eval_rename]
    exact hp x ((hz x).mp hx)
  obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp hrad
  rw [← map_pow] at hk
  let x₀ : σ ⊕ τ → ℂ := Sum.elim (fun _ => 0) y
  have hx₀ : eval x₀ (rename Sum.inr (p ^ k)) ≠ 0 := by
    rw [eval_rename, map_pow]
    exact pow_ne_zero k hy
  obtain ⟨q, hq, hJ, hqy⟩ := bounded_separator hm (hN f hf) x₀ _ hk
    (right_of_rename (p ^ k) (fun he => hx₀ (by rw [he, map_zero]))) hx₀
  refine ⟨q, hq, ?_, hqy⟩
  intro x hx
  rw [← eval_rename]
  exact (hz x).mpr hx _ hJ

/-- Equations of uniformly bounded degree suffice to define the Zariski
closure of a complex polynomial image. -/
theorem uniform_polynomial_image (σ τ : Type) [Finite σ] [Finite τ] (b : ℕ) :
    ∃ N : ℕ, ∀ (f : τ → MvPolynomial σ ℂ), (∀ j, (f j).totalDegree ≤ b) →
      ∀ (y : τ → ℂ),
        y ∈ zeroLocus ℂ (vanishingIdeal ℂ
          (Set.range (fun x : σ → ℂ => fun j => eval x (f j)))) ↔
        ∀ p : MvPolynomial τ ℂ, p.totalDegree ≤ N →
          (∀ x : σ → ℂ, eval (fun j => eval x (f j)) p = 0) → eval y p = 0 := by
  obtain ⟨N, hN⟩ := uniform_projection σ τ τ (max 1 b)
  refine ⟨N, ?_⟩
  intro f hf y
  let g (j : τ) : MvPolynomial (σ ⊕ τ) ℂ := X (Sum.inr j) - rename Sum.inl (f j)
  have hg (j : τ) : (g j).totalDegree ≤ max 1 b :=
    (totalDegree_sub _ _).trans (max_le_max (totalDegree_X _).le
      ((totalDegree_rename_le _ _).trans (hf j)))
  constructor
  · intro hy p _ hp
    apply hy p
    rintro _ ⟨x, rfl⟩
    exact hp x
  · intro hy p hp
    change eval y p = 0
    by_contra hn
    have h (x : σ ⊕ τ → ℂ) (hx : ∀ j, eval x (g j) = 0) :
        eval (x ∘ Sum.inr) p = 0 := by
      apply hp
      refine ⟨x ∘ Sum.inl, funext fun j => ?_⟩
      have he := hx j
      simp only [g, map_sub, eval_X, eval_rename, sub_eq_zero] at he
      exact he.symm
    obtain ⟨q, hq, hvan, hqy⟩ := hN g hg p y h hn
    apply hqy
    apply hy q hq
    intro x
    apply hvan (Sum.elim x (fun j => eval x (f j)))
    intro j
    simp only [g, map_sub, eval_X, eval_rename, sub_eq_zero]
    rfl

end ZilberPink.Elimination
