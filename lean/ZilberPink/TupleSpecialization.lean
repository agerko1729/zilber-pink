import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Topology.Algebra.MvPolynomial
import ZilberPink.AlgebraicScalarDensity
import ZilberPink.NearbyRoots
import ZilberPink.PolynomialSpecialization

/-!
# Nearby algebraic points preserving all algebraic relations

Induct on the number of coordinates. After specializing the
tail, either the leading coordinate is free, or one polynomial
relation controls all the others wherever its leading
coefficient stays nonzero. A complex root persists nearby.
No smoothness or countability assumption is needed.
-/

namespace ZilberPink.Specialization

open Filter MvPolynomial
open scoped Topology

variable {n : ℕ}

private abbrev K := ↥(algebraicClosure ℚ ℂ)

/-- Every polynomial relation over the algebraic numbers
at the first tuple holds at the second. -/
def Specializes (x y : Fin n → ℂ) : Prop :=
  ∀ f : MvPolynomial (Fin n) (algebraicClosure ℚ ℂ),
    eval₂ (algebraMap _ ℂ) x f = 0 → eval₂ (algebraMap _ ℂ) y f = 0

/-- Evaluation at a complex tuple of polynomials with algebraic coefficients. -/
noncomputable def value (x : Fin n → ℂ) : MvPolynomial (Fin n) K →+* ℂ :=
  eval₂Hom (algebraMap _ ℂ) x

theorem continuous_value (f : MvPolynomial (Fin n) K) :
    Continuous (fun x => value x f) := by
  simp only [value, coe_eval₂Hom, eval₂_eq_eval_map]
  exact (MvPolynomial.map _ f).continuous_eval

private theorem algebraic_value {x : Fin n → ℂ} (hx : ∀ i, IsAlgebraic ℚ (x i))
    (f : MvPolynomial (Fin n) K) : IsAlgebraic ℚ (value x f) := by
  induction f using MvPolynomial.induction_on with
  | C a =>
    rw [value, eval₂Hom_C]
    exact mem_algebraicClosure_iff.mp a.property
  | add _ _ hp hq => rw [map_add]; exact hp.add hq
  | mul_X f i hp =>
    rw [map_mul]
    exact hp.mul (by simpa [value] using hx i)

theorem value_cons (z : ℂ) (x : Fin n → ℂ) (f : MvPolynomial (Fin (n + 1)) K) :
    value (Fin.cons z x) f = (finSuccEquiv K n f).eval₂ (value x) z := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [value, finSuccEquiv_apply]
  | add _ _ hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X f i hp =>
    rw [map_mul, map_mul, Polynomial.eval₂_mul, hp]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [value, finSuccEquiv_X_zero]
    · simp [value, finSuccEquiv_X_succ]

theorem cons_of_transfer {z w : ℂ} {x y : Fin n → ℂ}
    (h : ∀ p : Polynomial (MvPolynomial (Fin n) K),
      p.eval₂ (value x) z = 0 → p.eval₂ (value y) w = 0) :
    Specializes (Fin.cons z x) (Fin.cons w y) := by
  intro f
  change value (Fin.cons z x) f = 0 → value (Fin.cons w y) f = 0
  rw [value_cons, value_cons]
  exact h _

private theorem dense_cons (z : ℂ) (x : Fin n → ℂ)
    (hx : x ∈ closure {y | (∀ i, IsAlgebraic ℚ (y i)) ∧ Specializes x y}) :
    Fin.cons z x ∈ closure {y | (∀ i, IsAlgebraic ℚ (y i)) ∧ Specializes (Fin.cons z x) y} := by
  apply mem_closure_iff_nhds.mpr
  intro U hU
  let c : ℂ × (Fin n → ℂ) → Fin (n + 1) → ℂ := fun t => Fin.cons t.1 t.2
  have hc : Continuous c := continuous_pi fun i =>
    Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i
  have hmem : c ⁻¹' U ∈ 𝓝 (z, x) := hc.continuousAt hU
  obtain ⟨A, hA, B, hB, hsub⟩ := mem_nhds_prod_iff.mp hmem
  suffices ∃ w ∈ A, ∃ y ∈ B, IsAlgebraic ℚ w ∧ (∀ i, IsAlgebraic ℚ (y i)) ∧
      Specializes (Fin.cons z x) (Fin.cons w y) by
    obtain ⟨w, hw, y, hy, haw, hay, hsp⟩ := this
    exact ⟨_, hsub (show (w, y) ∈ A ×ˢ B from ⟨hw, hy⟩), Fin.cases haw hay, hsp⟩
  rcases one_step (value x) z with hf | ⟨p, hp, hl, hstep⟩
  · obtain ⟨y, hy, ha, hs⟩ := mem_closure_iff_nhds.mp hx B hB
    obtain ⟨w, hw, hw'⟩ := algebraic_near z hA
    exact ⟨w, hw, y, hy, hw', ha, cons_of_transfer (hf (value y) hs w)⟩
  · have hn := nearby_root (H := value) (fun f => (continuous_value f).continuousAt) p hl hp hA
    obtain ⟨y, ⟨hy, hl', w, hw, hroot⟩, ha, hs⟩ :=
      mem_closure_iff_nhds.mp hx _ (inter_mem hB hn)
    refine ⟨w, hw, y, hy, algebraic_root (algebraic_value ha) p hl' hroot, ha, ?_⟩
    exact cons_of_transfer (hstep (value y) hs w hl' hroot)

/-- Approximate a tuple by algebraic tuples satisfying every
polynomial equation over the algebraic numbers holding there. -/
theorem algebraic_dense (x : Fin n → ℂ) :
    x ∈ closure {y | (∀ i, IsAlgebraic ℚ (y i)) ∧ Specializes x y} := by
  induction n with
  | zero => exact subset_closure ⟨fun i => Fin.elim0 i, fun _ h => h⟩
  | succ n ih =>
    simpa only [Fin.cons_self_tail] using dense_cons (x 0) (Fin.tail x) (ih _)

end ZilberPink.Specialization
