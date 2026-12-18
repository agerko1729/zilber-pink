import ZilberPink.ArithmeticClosure
import ZilberPink.RegularRelations
import ZilberPink.TupleSpecialization

/-!
# Affine chart equations for arithmetic closure

On a standard chart, membership in the arithmetic closure of a
point is equivalent to specialization of the normalized coordinates
over the algebraic numbers. Homogenize a polynomial in these
coordinates using the coordinate equal to one on the chart.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open MvPolynomial Set Filter
open scoped Topology

local notation "K" => algebraicClosure ℚ ℂ
local notation "ι" => algebraMap K ℂ

variable {n : ℕ}

private theorem exists_chart_form (j : Fin n) (p : MvPolynomial (Fin n) K) :
    ∃ (q : MvPolynomial (Fin n) K) (d : ℕ), q.IsHomogeneous d ∧
      ∀ v : Vec n, v j = 1 → eval₂ ι v q = eval₂ ι v p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨C c, 0, isHomogeneous_C _ _, fun _ _ => rfl⟩
  | add p q hp hq =>
    obtain ⟨P, a, hP, heP⟩ := hp
    obtain ⟨Q, b, hQ, heQ⟩ := hq
    refine ⟨P * X j ^ b + X j ^ a * Q, a + b,
      (hP.mul (isHomogeneous_X_pow j b)).add ((isHomogeneous_X_pow j a).mul hQ), ?_⟩
    intro v hv
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, hv, one_pow, mul_one, one_mul,
      heP v hv, heQ v hv]
  | mul_X p i hp =>
    obtain ⟨P, a, hP, heP⟩ := hp
    exact ⟨P * X i, a + 1, hP.mul (isHomogeneous_X _ _),
      fun v hv => by rw [eval₂_mul, eval₂_mul, heP v hv]⟩

variable {X : Type} [TopologicalSpace X] (M : ProjectiveModel X n) {x y : X} {j : Fin n}

private theorem eval_chart_iff {f : MvPolynomial (Fin n) ℂ} {d : ℕ}
    (hf : f.IsHomogeneous d) (hx : M.rep x j ≠ 0) :
    eval (M.chart j x) f = 0 ↔ eval (M.rep x) f = 0 := by
  have he : M.chart j x = (M.rep x j)⁻¹ • M.rep x := funext fun i => div_eq_inv_mul _ _
  rw [he, Chow.eval_smul_of_homogeneous hf, mul_eq_zero,
    or_iff_right (pow_ne_zero _ (inv_ne_zero hx))]

/-- Within a common chart the equations for arithmetic closure
can be read directly on the normalized coordinates. -/
theorem mem_arithmeticClosure_iff_chart (hx : M.rep x j ≠ 0) (hy : M.rep y j ≠ 0) :
    y ∈ M.arithmeticClosure {x} ↔ Specialization.Specializes (M.chart j x) (M.chart j y) := by
  constructor
  · intro h p hp
    obtain ⟨q, d, hq, he⟩ := exists_chart_form j p
    let f := MvPolynomial.map ι q
    have hf : f.IsHomogeneous d := hq.map ι
    let A := {z | eval (M.rep z) f = 0}
    have hA : Chow.DefinedOverAlgebraics M.chow A := by
      refine ⟨{f}, ?_, ?_⟩
      · intro g hg
        have : g = f := Finset.mem_singleton.mp hg
        subst g
        exact ⟨⟨d, hf⟩, Chow.algebraic_map q⟩
      · ext z
        change eval (M.rep z) f = 0 ↔ z ∈ Set.univ ∧ ∀ g ∈ ({f} : Finset _), eval (M.rep z) g = 0
        simp
    have hh (z : X) (hz : M.rep z j ≠ 0) : z ∈ A ↔ eval₂ ι (M.chart j z) p = 0 := by
      change eval (M.rep z) f = 0 ↔ _
      rw [← M.eval_chart_iff hf hz, show f = MvPolynomial.map ι q from rfl, eval_map,
        he _ (div_self hz)]
    exact (hh y hy).mp (M.arithmeticClosure_minimal hA (singleton_subset_iff.mpr
      ((hh x hx).mpr hp)) h)
  · intro h
    apply mem_sInter.mpr
    rintro A ⟨⟨F, hF, rfl⟩, hsub⟩
    refine ⟨mem_univ y, fun f hf => ?_⟩
    obtain ⟨⟨d, hd⟩, ha⟩ := hF f hf
    apply (M.eval_chart_iff hd hy).mp
    have hv := (M.eval_chart_iff hd hx).mpr ((hsub (mem_singleton x)).2 f hf)
    obtain ⟨p, he⟩ := Chow.exists_algebraic_lift (I := Fin n) ha
    rw [← he, eval_map] at hv ⊢
    exact h p hv

/-- A germ landing in the central point's arithmetic closure
preserves all algebraic polynomial relations of its chart. -/
theorem algebraicRelationsPersist_chart {d : ℕ} {b : Vec d → X}
    (hj : ∀ᶠ t in 𝓝 (0 : Vec d), M.rep (b t) j ≠ 0)
    (hb : ∀ᶠ t in 𝓝 (0 : Vec d), b t ∈ M.arithmeticClosure {b 0}) :
    AlgebraicRelationsPersist (M.chart j ∘ b) := by
  intro p hp
  filter_upwards [hj, hb] with t ht hm
  exact (M.mem_arithmeticClosure_iff_chart hj.self_of_nhds ht).mp hm p hp

end ZilberPink.Coordinates.ProjectiveModel
