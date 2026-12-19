import ZilberPink.AALLine
import ZilberPink.RelativePuncturesResultant

/-!
# Parallel arithmetic lines surjective on the fundamental group

The excluded offsets are tested by one fixed polynomial. A second
polynomial with algebraic coefficients suffices at algebraic offsets.
-/

namespace ZilberPink.PathCover

open Coordinates PolynomialOpen PrimeChart.ArithmeticProjection Set Function Topology
noncomputable section

variable {d : ℕ} {p : Poly (d+1)}

structure ParallelSlices (p : Poly (d+1)) where
  v : Vec (d+1)
  algebraic : ∀ i, IsAlgebraic ℚ (v i)
  ne : v 0 ≠ 0
  f : Polynomial (Poly d)
  monic : f.Monic
  valid : ∀ y, MvPolynomial.eval (tilt v ne y) p ≠ 0 ↔ y ∈ region f
  q : Poly d
  nonzero : q ≠ 0
  good : ∀ x, MvPolynomial.eval x q ≠ 0 → x ∈ PolynomialOpen.good f

theorem exists_parallelSlices (hp : p ≠ 0) : Nonempty (ParallelSlices p) := by
  obtain ⟨v,hva,hv,hn⟩ := algebraic_direction hp
  obtain ⟨f,hm,he⟩ := monic_tilt_of p v hv hn
  obtain ⟨q,hq,hg⟩ := exists_good_open f hm
  exact ⟨⟨v,hva,hv,f,hm,he,q,hq,hg⟩⟩

namespace ParallelSlices

variable (A : ParallelSlices p)

def offsets : Set (Vec d) := {x | MvPolynomial.eval x A.q ≠ 0}

theorem arithmetic_offsets : ∃ h : Poly d, Algebraic h ∧ h ≠ 0 ∧
    ∀ w, (∀ i, IsAlgebraic ℚ (w i)) → MvPolynomial.eval w h ≠ 0 → w ∈ A.offsets := by
  let S := {w | (∀ i, IsAlgebraic ℚ (w i)) ∧ MvPolynomial.eval w A.q = 0}
  have hs : Invariant S := by
    intro σ w hw
    rw [show σ ∘ w = w from funext fun i => σ.fix (hw.1 i)]
    exact hw
  obtain ⟨h,hh,hn,he⟩ := hs.nonzero_equation A.nonzero (fun _ h => h.2)
  exact ⟨h,hh,hn,fun w hw hz he' => hz (he w ⟨hw,he'⟩)⟩

def param : Poly (d+1) := MvPolynomial.X 0 * MvPolynomial.C (A.v 0)⁻¹

theorem algebraic_param : Algebraic A.param := by
  let w : algebraicClosure ℚ ℂ := ⟨A.v 0,mem_algebraicClosure_iff.mpr (A.algebraic 0)⟩
  let q : MvPolynomial (Fin (d+1)) (algebraicClosure ℚ ℂ) := MvPolynomial.X 0 * MvPolynomial.C w⁻¹
  have hq : q.map (algebraMap (algebraicClosure ℚ ℂ) ℂ) = A.param := by
    simp only [q,map_mul,MvPolynomial.map_X,MvPolynomial.map_C,map_inv₀]
    rfl
  rw [← hq]
  exact Chow.algebraic_map q

def line (a : A.offsets) : AffineSlice p := by
  let D := {u : Vec (d+1) | MvPolynomial.eval u p ≠ 0}
  have hd : IsOpen D := isOpen_ne_fun p.continuous_eval continuous_const
  let E : region A.f ≃ₜ D := (tilt A.v A.ne).subtype (fun t => (A.valid t).symm)
  let b := fiberPoint A.monic a.val
  let j : C(region A.f, D) := ⟨E,E.continuous⟩
  let i := j.comp (atFiber A.monic a.val)
  let t : Vec (d+1) := Fin.cons 0 a.val
  have ht (z : ℂ) : tilt A.v A.ne (Fin.cons z a.val) = t + z • A.v := by
    funext k
    cases k using Fin.cases <;> simp [tilt,t,mul_comm]
  have hform (z : punctured (roots A.f a.val)) : (i z).val = t + z.val • A.v := ht z.val
  refine ⟨roots A.f a.val,b,t,A.v,A.param,i,hform,?_,?_,?_⟩
  · intro z hz
    rw [← ht] at hz
    exact (mem_region A.monic).mp ((A.valid _).mp hz)
  · intro z
    rw [param,map_mul,MvPolynomial.eval_X,MvPolynomial.eval_C]
    change (i z).val 0 * (A.v 0)⁻¹ = z.val
    rw [hform z]
    simp [t,A.ne]
  have hl := (bijective_loops (hasBasis_of_isOpen (open_region A.f)) (hasBasis_of_isOpen hd) E
    (atFiber A.monic a.val b)).2
  exact surjective_comp hl (fiber_surjective A.monic (A.good _ a.property))

theorem arithmetic_line (a : A.offsets) (ha : ∀ i, IsAlgebraic ℚ (a.val i)) : (A.line a).Arithmetic := by
  refine ⟨?_,A.algebraic,A.algebraic_param⟩
  intro j
  cases j using Fin.cases
  · exact isAlgebraic_zero
  · exact ha _

end ParallelSlices
end
end ZilberPink.PathCover
