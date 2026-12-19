import ZilberPink.AALDescent
import ZilberPink.PrimeChartLocus

/-!
# Arithmetic invariance of the simple fibers

All coordinate equations may be conjugated. The intrinsic
simple-root criterion therefore has an invariant failure set.
-/

namespace ZilberPink.PrimeChart.ArithmeticProjection

open Coordinates Set Function

variable {n d : ℕ} {S V : Set (Vec n)} {E : Fin d → Pol n}

private theorem cancel (σ : ArithmeticAut) (v : Vec n) : σ ∘ (σ.symm ∘ v) = v :=
  funext fun i => σ.apply_symm_apply (v i)

theorem Invariant.complement (h : Invariant S) : Invariant Sᶜ := by
  intro σ v hv hm
  exact hv ((cancel σ.symm v) ▸ h σ.symm _ hm)

theorem Invariant.locus {P : Spec n} (hS : Invariant S)
    (hP : ∀ p, p ∈ P.asIdeal ↔ ∀ x ∈ S, MvPolynomial.eval x p = 0) : Invariant (PrimeChart.locus P) := by
  intro σ x hx p hp
  by_contra hn
  obtain ⟨f,hf,he,hne⟩ := hS.separator ((hP _).mp hp) hn
  exact hne (by rw [eval_arithmetic σ _ hf,hx _ ((hP _).mpr he),map_zero])

def Simple (S V : Set (Vec n)) (E : Fin d → Pol n) : Set (Vec d) := {t |
  ∀ v ∈ V, values E v = t → v ∈ S ∧ ∃ f : Fin n → Polynomial (Pol d),
    (∀ x ∈ V, ∀ i, (f i).eval₂ (MvPolynomial.eval (values E x)) (x i) = 0) ∧
    ∀ i, (f i).derivative.eval₂ (MvPolynomial.eval t) (v i) ≠ 0}

private theorem eval_conjugate (σ : ArithmeticAut) (p : Polynomial (Pol d)) (t : Vec d) (z : ℂ) :
    (p.map (MvPolynomial.map σ.toRingHom)).eval₂ (MvPolynomial.eval (σ ∘ t)) (σ z) =
      σ (p.eval₂ (MvPolynomial.eval t) z) := by
  have he : (MvPolynomial.eval (σ ∘ t)).comp (MvPolynomial.map σ.toRingHom) =
      σ.toRingHom.comp (MvPolynomial.eval t) := RingHom.ext fun p => (MvPolynomial.map_eval σ.toRingHom t p).symm
  rw [Polynomial.eval₂_map,he]
  exact (Polynomial.hom_eval₂ p _ σ.toRingHom z).symm

theorem invariant_simple (hS : Invariant S) (hV : Invariant V) (hE : ∀ i, Algebraic (E i)) :
    Invariant (Simple S V E) := by
  intro σ t ht y hy hey
  let z := σ.symm ∘ y
  have hz : z ∈ V := hV σ.symm y hy
  have he : values E z = t := by
    rw [show z = σ.symm ∘ y from rfl,values_arithmetic hE,hey]
    exact cancel σ.symm t
  obtain ⟨hm,f,hf,hd⟩ := ht z hz he
  refine ⟨(cancel σ y) ▸ hS σ z hm, fun i => (f i).map (MvPolynomial.map σ.toRingHom),?_,?_⟩
  · intro x hx i
    let u := σ.symm ∘ x
    have hu : values E x = σ ∘ values E u := by
      rw [← values_arithmetic hE]
      exact congrArg (values E) (cancel σ x).symm
    change ((f i).map _).eval₂ _ _ = 0
    rw [hu,show x i = σ (u i) from (σ.apply_symm_apply _).symm,eval_conjugate,hf u (hV σ.symm _ hx),map_zero]
  intro i
  change ((f i).map _).derivative.eval₂ _ _ ≠ 0
  rw [Polynomial.derivative_map,show y i = σ (z i) from (σ.apply_symm_apply _).symm,eval_conjugate]
  exact (map_ne_zero σ).mpr (hd i)

end ZilberPink.PrimeChart.ArithmeticProjection
