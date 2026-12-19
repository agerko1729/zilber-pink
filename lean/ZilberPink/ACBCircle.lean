import Mathlib.Topology.ContinuousMap.StoneWeierstrass
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Analytic.Constructions

/-!
# Harmonic approximation on circles

Real parts of monomials in the coordinate and its conjugate
generate a dense real algebra on a circle. There each such
term is the real part of an entire function.
-/

namespace ZilberPink.Coordinates.PuncturedLine

open Metric Set Filter
open scoped Topology

private abbrev RingAt (R : ℝ) := sphere (0 : ℂ) R

variable {R : ℝ}

private noncomputable def term (R : ℝ) (c : ℂ) (m n : ℕ) : C(RingAt R, ℝ) :=
  ⟨fun z => (c * z.val^m * (star z.val)^n).re, by fun_prop⟩

private inductive Terms (R : ℝ) : C(RingAt R, ℝ) → Prop where
  | term (c : ℂ) (m n : ℕ) : Terms R (term R c m n)
  | add {f g} : Terms R f → Terms R g → Terms R (f + g)

private theorem term_mul (c d : ℂ) (m n k l : ℕ) :
    term R c m n * term R d k l =
      term R (c*d/2) (m+k) (n+l) + term R (c*star d/2) (m+l) (n+k) := by
  ext z
  let u := c * z.val^m * (star z.val)^n
  let v := d * z.val^k * (star z.val)^l
  have he (a b : ℂ) : a.re * b.re = (a*b/2).re + (a*star b/2).re := by
    simp [Complex.mul_re]
    ring
  change u.re * v.re = (c*d/2 * z.val^(m+k) * (star z.val)^(n+l)).re +
    (c*star d/2 * z.val^(m+l) * (star z.val)^(n+k)).re
  rw [he]
  have h₁ : u*v/2 = c*d/2 * z.val^(m+k) * (star z.val)^(n+l) := by
    dsimp only [u, v]
    rw [pow_add, pow_add]
    ring
  have h₂ : u*star v/2 = c*star d/2 * z.val^(m+l) * (star z.val)^(n+k) := by
    simp only [u, v, star_mul, star_pow, star_star, pow_add]
    ring
  rw [h₁, h₂]

private theorem Terms.mul {f g : C(RingAt R, ℝ)} (hf : Terms R f) (hg : Terms R g) : Terms R (f*g) := by
  induction hf with
  | add _ _ ih ih' => rw [add_mul]; exact .add ih ih'
  | term c m n =>
    induction hg with
    | term d k l => rw [term_mul]; exact .add (.term ..) (.term ..)
    | add _ _ ih ih' => rw [mul_add]; exact .add ih ih'

private noncomputable def terms (R : ℝ) : Subalgebra ℝ C(RingAt R, ℝ) where
  carrier := {f | Terms R f}
  mul_mem' := Terms.mul
  add_mem' := Terms.add
  algebraMap_mem' x := by
    have he : algebraMap ℝ C(RingAt R, ℝ) x = term R x 0 0 := by ext z; simp [term]
    rw [he]
    exact .term ..

private theorem separates (R : ℝ) : (terms R).SeparatesPoints := by
  intro x y hxy
  by_cases h : x.val.re = y.val.re
  · have hn : x.val.im ≠ y.val.im := fun he => hxy (Subtype.ext (Complex.ext h he))
    exact ⟨_, ⟨term R (-Complex.I) 1 0, Terms.term .., rfl⟩, by simpa [term] using hn⟩
  exact ⟨_, ⟨term R 1 1 0, Terms.term .., rfl⟩, by simpa [term] using h⟩

private theorem term_entire (c : ℂ) (m n : ℕ) :
    ∃ b : ℂ → ℂ, (∀ z, AnalyticAt ℂ b z) ∧ ∀ z : RingAt R, (b z.val).re = term R c m n z := by
  induction m generalizing c n with
  | zero =>
    refine ⟨fun z => star c * z^n, fun _ => analyticAt_const.fun_mul (analyticAt_id.pow n), fun z => ?_⟩
    change (star c * z.val^n).re = (c * z.val^0 * (star z.val)^n).re
    rw [pow_zero, mul_one, ← Complex.conj_re (c * (star z.val)^n)]
    simp
  | succ m ih =>
    cases n with
    | zero =>
      refine ⟨fun z => c * z^(m+1), fun _ => analyticAt_const.fun_mul (analyticAt_id.pow _), ?_⟩
      intro z
      simp [term]
    | succ n =>
      obtain ⟨b, hb, he⟩ := ih (c * (R : ℂ)^2) n
      refine ⟨b, hb, fun z => ?_⟩
      have hz : ‖z.val‖ = R := by simp [RingAt]
      have heq : z.val * star z.val = (R : ℂ)^2 := by
        rw [Complex.star_def, Complex.mul_conj, ← Complex.sq_norm, hz, Complex.ofReal_pow]
      rw [he]
      change (c * (R : ℂ)^2 * z.val^m * (star z.val)^n).re =
        (c * z.val^(m+1) * (star z.val)^(n+1)).re
      rw [← heq, pow_succ, pow_succ]
      congr 1
      ring

private theorem Terms.entire {f : C(RingAt R, ℝ)} (hf : Terms R f) :
    ∃ b : ℂ → ℂ, (∀ z, AnalyticAt ℂ b z) ∧ ∀ z : RingAt R, (b z.val).re = f z := by
  induction hf with
  | term c m n => exact term_entire c m n
  | add _ _ ih ih' =>
    obtain ⟨b, hb, he⟩ := ih
    obtain ⟨c, hc, he'⟩ := ih'
    exact ⟨b+c, fun z => (hb z).add (hc z), fun z => congrArg₂ (· + ·) (he z) (he' z)⟩

theorem exists_harmonic_approx {u : ℂ → ℝ} (hu : ContinuousOn u (sphere 0 R))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ b : ℂ → ℂ, (∀ z, AnalyticAt ℂ b z) ∧ ∀ z, ‖z‖ = R → |(b z).re - u z| < ε := by
  obtain ⟨g,hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints
    (terms R) (separates R) (fun z => u z.val) (continuousOn_iff_continuous_restrict.mp hu) ε hε
  obtain ⟨b,hb,he⟩ := Terms.entire g.property
  refine ⟨b,hb,fun z hz => ?_⟩
  let t : RingAt R := ⟨z, by simpa [RingAt] using hz⟩
  rw [show (b z).re = g.val t from he t]
  exact hg t

end ZilberPink.Coordinates.PuncturedLine
