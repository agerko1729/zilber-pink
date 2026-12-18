import Mathlib.RingTheory.Noetherian.Basic
import ZilberPink.ComplexRational
import ZilberPink.FixedSpan
import ZilberPink.Period

/-!
# Rational equations for invariant complex loci

If a complex polynomial vanishes on a set invariant under all
field automorphisms, any point it separates can be separated
by a rational polynomial using only monomials of the original
one. Finite generation then preserves the same degree bounds
for equations on an arbitrary ambient domain, including GL.
-/

namespace ZilberPink.RationalEquations

open MvPolynomial Set

variable {I : Type}

theorem eval_comp_aut (σ : ℂ ≃+* ℂ) (x : I → ℂ) (p : MvPolynomial I ℂ) :
    eval (σ ∘ x) p = σ (eval x (p.map σ.symm.toRingHom)) := by
  have he : σ.symm.toRingHom ∘ (σ ∘ x) = x := funext fun i => σ.symm_apply_apply (x i)
  have h := MvPolynomial.map_eval σ.symm.toRingHom (σ ∘ x) p
  rw [he] at h
  exact (σ.apply_symm_apply _).symm.trans (congrArg σ h)

private noncomputable def form (D : Finset (I →₀ ℕ)) : Matrix D Unit ℂ →ₗ[ℂ] MvPolynomial I ℂ where
  toFun v := ∑ e : D, monomial e.val (v e ())
  map_add' v u := by simp only [Matrix.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c v := by simp only [Matrix.smul_apply, map_smul, Finset.smul_sum, RingHom.id_apply]

private theorem form_coeff (p : MvPolynomial I ℂ) :
    form p.support (fun e _ => p.coeff e.val) = p :=
  (Finset.sum_coe_sort p.support (fun e => monomial e (p.coeff e))).trans p.as_sum.symm

private noncomputable def equations (D : Finset (I →₀ ℕ)) (S : Set (I → ℂ)) :
    Submodule ℂ (Matrix D Unit ℂ) where
  carrier := {v | ∀ x ∈ S, eval x (form D v) = 0}
  zero_mem' x _ := by simp
  add_mem' hv hu x hx := by rw [map_add, map_add, hv x hx, hu x hx, add_zero]
  smul_mem' c v hv x hx := by rw [map_smul, smul_eval, hv x hx, mul_zero]

variable {S : Set (I → ℂ)} (hs : ∀ (σ : ℂ ≃+* ℂ), ∀ x ∈ S, σ ∘ x ∈ S)

include hs in
private theorem map_mem_equations (D : Finset (I →₀ ℕ)) (σ : ℂ ≃+* ℂ)
    (v : Matrix D Unit ℂ) (hv : v ∈ equations D S) : v.map σ ∈ equations D S := by
  have hm : (form D v).map σ.toRingHom = form D (v.map σ) := by
    change MvPolynomial.map σ.toRingHom (∑ e : D, monomial e.val (v e ())) = _
    rw [map_sum]
    simp only [map_monomial]
    rfl
  intro x hx
  have he : σ.toRingHom ∘ (σ.symm ∘ x) = x := funext fun i => σ.apply_symm_apply (x i)
  rw [← hm, ← he, ← MvPolynomial.map_eval, hv _ (hs σ.symm x hx), map_zero]

include hs in
theorem exists_separator {p : MvPolynomial I ℂ} (hp : ∀ y ∈ S, eval y p = 0)
    {x : I → ℂ} (hx : eval x p ≠ 0) :
    ∃ q : MvPolynomial I ℚ, q.support ⊆ p.support ∧
      (∀ y ∈ S, eval₂ (algebraMap ℚ ℂ) y q = 0) ∧ eval₂ (algebraMap ℚ ℂ) x q ≠ 0 := by
  classical
  have hn : ¬ equations p.support S ≤ equations p.support {x} := by
    intro h
    have hv : (fun (e : p.support) (_ : Unit) => p.coeff e.val) ∈ equations p.support S := by
      intro y hy
      rw [form_coeff]
      exact hp y hy
    have hh := h hv x (mem_singleton x)
    rw [form_coeff] at hh
    exact hx hh
  rw [← FixedSpan.span_fixed (equations p.support S) (map_mem_equations hs _), Submodule.span_le] at hn
  obtain ⟨v, ⟨hv, hf⟩, hne⟩ := not_subset.mp hn
  have hr (e : p.support) : ∃ a : ℚ, (a : ℂ) = v e () :=
    rational_of_fixed fun σ => congrFun (congrFun (hf σ) e) ()
  choose a ha using hr
  let q := ∑ e : p.support, monomial e.val (a e)
  have he : MvPolynomial.map (algebraMap ℚ ℂ) q = form p.support v := by
    simp only [q, map_sum, map_monomial]
    exact Finset.sum_congr rfl fun e _ => congrArg (monomial e.val) (ha e)
  refine ⟨q, ?_, ?_, ?_⟩
  · intro b hb
    by_contra h
    apply mem_support_iff.mp hb
    rw [show q = ∑ e : p.support, monomial e.val (a e) from rfl, coeff_sum]
    refine Finset.sum_eq_zero fun e _ => ?_
    have he : e.val ≠ b := fun he => h (he ▸ e.property)
    simp [coeff_monomial, he]
  · intro y hy
    rw [← eval_map, he]
    exact hv y hy
  · rw [← eval_map, he]
    exact fun hz => hne (fun y hy => (mem_singleton_iff.mp hy).symm ▸ hz)

variable {X : Type*} {η : X → I → ℂ} {D Z : Set X} {E : Set (MvPolynomial I ℂ)}

/-- Descent in any coordinate presentation, relative to the domain
of the equations. Each rational equation is supported on the
monomials of one of the original complex equations. -/
theorem exists_finite_equations [Finite I]
    (hinv : ∀ (σ : ℂ ≃+* ℂ), ∀ x ∈ Z, σ ∘ η x ∈ η '' Z)
    (he : Z = {x | x ∈ D ∧ ∀ p ∈ E, eval (η x) p = 0}) :
    ∃ F : Finset (MvPolynomial I ℚ), (∀ q ∈ F, ∃ p ∈ E, q.support ⊆ p.support) ∧
      Z = {x | x ∈ D ∧ ∀ q ∈ F, eval₂ (algebraMap ℚ ℂ) (η x) q = 0} := by
  let T := {q : MvPolynomial I ℚ | (∃ p ∈ E, q.support ⊆ p.support) ∧
    ∀ y ∈ η '' Z, eval₂ (algebraMap ℚ ℂ) y q = 0}
  have hf : (Ideal.span T).FG := IsNoetherian.noetherian _
  obtain ⟨F, hFT, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset T).mp hf
  refine ⟨F, fun q hq => (hFT hq).1, ?_⟩
  have hs : ∀ (σ : ℂ ≃+* ℂ), ∀ y ∈ η '' Z, σ ∘ y ∈ η '' Z := by
    rintro σ _ ⟨x, hx, rfl⟩
    exact hinv σ x hx
  ext x
  constructor
  · exact fun hx => ⟨(he ▸ hx).1, fun q hq => (hFT hq).2 _ ⟨x, hx, rfl⟩⟩
  · rintro ⟨hx, hv⟩
    rw [he]
    refine ⟨hx, fun p hp => ?_⟩
    by_contra hn
    have hp' : ∀ y ∈ η '' Z, eval y p = 0 := by
      rintro _ ⟨z, hz, rfl⟩
      exact (he ▸ hz).2 p hp
    obtain ⟨q, hq, hm, hne⟩ := exists_separator hs hp' hn
    have hker : T ⊆ RingHom.ker (eval₂Hom (algebraMap ℚ ℂ) (η x)) := by
      rw [← Submodule.span_le, hspan, Submodule.span_le]
      exact hv
    exact hne (hker ⟨⟨p, hp, hq⟩, hm⟩)

theorem exists_bounded_equations [Finite I] {d : ℕ}
    (hinv : ∀ (σ : ℂ ≃+* ℂ), ∀ x ∈ Z, σ ∘ η x ∈ η '' Z)
    (he : Z = {x | x ∈ D ∧ ∀ p ∈ E, eval (η x) p = 0}) (hd : ∀ p ∈ E, p.totalDegree ≤ d) :
    ∃ F : Finset (MvPolynomial I ℚ), (∀ q ∈ F, q.totalDegree ≤ d) ∧
      Z = {x | x ∈ D ∧ ∀ q ∈ F, eval₂ (algebraMap ℚ ℂ) (η x) q = 0} := by
  obtain ⟨F, hF, he⟩ := exists_finite_equations hinv he
  refine ⟨F, fun q hq => ?_, he⟩
  obtain ⟨p, hp, hs⟩ := hF q hq
  exact (show q.totalDegree ≤ p.totalDegree from Finset.sup_mono hs).trans (hd p hp)

end ZilberPink.RationalEquations

namespace ZilberPink.Coordinates

open MvPolynomial

variable {r : ℕ} {G : Set (Mat r)} {E : Set (MvPolynomial (Fin r × Fin r) ℂ)}

theorem eval_map_matrix_aut (σ : ℂ ≃+* ℂ) (T : Mat r) (p : MvPolynomial (Fin r × Fin r) ℂ) :
    eval (fun ij => (T.map σ) ij.1 ij.2) p = σ (eval (fun ij => T ij.1 ij.2) (p.map σ.symm.toRingHom)) :=
  RationalEquations.eval_comp_aut σ (fun ij : Fin r × Fin r => T ij.1 ij.2) p

variable (hs : ∀ (σ : ℂ ≃+* ℂ), ∀ T ∈ G, T.map σ ∈ G)
    (he : G = {g | g.det ≠ 0 ∧ ∀ f ∈ E, eval (fun ij => g ij.1 ij.2) f = 0})

include hs he in
theorem exists_rational_matrix_equations :
    ∃ F : Set (MvPolynomial (Fin r × Fin r) ℚ), G = {g | g.det ≠ 0 ∧ ∀ f ∈ F,
      eval₂ (algebraMap ℚ ℂ) (fun ij => g ij.1 ij.2) f = 0} := by
  obtain ⟨F, _, hF⟩ := RationalEquations.exists_finite_equations
    (η := fun (g : Mat r) (ij : Fin r × Fin r) => g ij.1 ij.2) (D := {g | g.det ≠ 0})
    (fun σ T hT => ⟨T.map σ, hs σ T hT, rfl⟩) he
  exact ⟨F, hF⟩

include hs he in
theorem exists_bounded_rational_matrix_equations {d : ℕ} (hd : ∀ f ∈ E, f.totalDegree ≤ d) :
    ∃ F : Set (MvPolynomial (Fin r × Fin r) ℚ), (∀ f ∈ F, f.totalDegree ≤ d) ∧
      G = {g | g.det ≠ 0 ∧ ∀ f ∈ F, eval₂ (algebraMap ℚ ℂ) (fun ij => g ij.1 ij.2) f = 0} := by
  obtain ⟨F, hf, hF⟩ := RationalEquations.exists_bounded_equations
    (η := fun (g : Mat r) (ij : Fin r × Fin r) => g ij.1 ij.2) (D := {g | g.det ≠ 0})
    (fun σ T hT => ⟨T.map σ, hs σ T hT, rfl⟩) he hd
  exact ⟨F, hf, hF⟩

end ZilberPink.Coordinates
