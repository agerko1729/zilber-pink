import Mathlib.Algebra.Polynomial.Homogenize
import ZilberPink.OrdinaryComparison

/-!
# Algebraic slopes on a graph germ

Rational polynomial relations determine an algebraic ratio up to finitely
many possibilities. Continuity selects the central ratio. In rank two this
restricts the infinitesimal marking directions if the original frame has
a constant first line.
-/

namespace ZilberPink.Coordinates

open Filter
open scoped Topology

/-- Homogenize the minimal polynomial of the slope in the two indicated
entries. The other roots can be excluded near the center. -/
theorem RelationsPersist.algebraic_ratio {d : ℕ} {I J : Type} {F : Vec d → Matrix I J ℂ}
    (h : RelationsPersist F) {i j : I × J} {τ : ℂ} (hτ : IsAlgebraic ℚ τ)
    (hi : ContinuousAt (fun t => F t i.1 i.2) 0)
    (hj : ContinuousAt (fun t => F t j.1 j.2) 0)
    (h₀ : F 0 j.1 j.2 ≠ 0) (he : F 0 i.1 i.2 = τ * F 0 j.1 j.2) :
    ∀ᶠ t in 𝓝 0, F t i.1 i.2 = τ * F t j.1 j.2 := by
  let f := fun t => F t i.1 i.2 / F t j.1 j.2
  have hf : ContinuousAt f 0 := hi.div hj h₀
  have hf₀ : f 0 = τ := (div_eq_iff h₀).mpr he
  let p := minpoly ℚ τ
  let q := p.map (algebraMap ℚ ℂ)
  have hq : q ≠ 0 := Polynomial.map_ne_zero (minpoly.ne_zero hτ.isIntegral)
  have hr : q.eval τ = 0 := by
    rw [show q = p.map (algebraMap ℚ ℂ) from rfl, Polynomial.eval_map,
      ← Polynomial.aeval_def]
    exact minpoly.aeval ℚ τ
  let P := MvPolynomial.rename ![i, j] (p.homogenize p.natDegree)
  have hP (t : Vec d) (ht : F t j.1 j.2 ≠ 0) :
      MvPolynomial.eval₂ (algebraMap ℚ ℂ) (fun ij => F t ij.1 ij.2) P =
        q.eval (f t) * F t j.1 j.2 ^ p.natDegree := by
    dsimp only [P]
    rw [MvPolynomial.eval₂_rename, ← MvPolynomial.eval_map, ← Polynomial.homogenize_map]
    exact Polynomial.eval_homogenize Polynomial.natDegree_map_le _ ht
  have hrel := h P (by rw [hP 0 h₀, hf₀, hr, zero_mul])
  have hs : IsClosed ({z | q.IsRoot z} \ {τ}) :=
    ((Polynomial.finite_setOf_isRoot hq).subset Set.diff_subset).isClosed
  have hv : ∀ᶠ t in 𝓝 0, f t ∉ {z | q.IsRoot z} \ {τ} :=
    hf (hs.isOpen_compl.mem_nhds (by simp [hf₀]))
  filter_upwards [hj.eventually_ne h₀, hrel, hv] with t ht hp hv
  rw [hP t ht] at hp
  have hz := (mul_eq_zero.mp hp).resolve_right (pow_ne_zero _ ht)
  apply (div_eq_iff ht).mp
  by_contra hn
  exact hv ⟨hz, hn⟩

namespace Variation.MarkedGraph

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
  {V : Variation M 2} {Y : Subvariety X} (q : V.MarkedGraph Y) {τ : ℂ}

/-- If the original first column spans the constant line of algebraic
slope τ, and the rational equations of the moving frame persist, the
marking preserves that line as a germ. -/
theorem preserves_algebraic_line (hτ : IsAlgebraic ℚ τ)
    (hS : ∀ᶠ t in 𝓝 0, q.S t 1 0 = τ * q.S t 0 0) (hg : RelationsPersist q.flagFrame) :
    ∀ᶠ t in 𝓝 0, q.Ψ t 1 0 + q.Ψ t 1 1 * τ = τ * (q.Ψ t 0 0 + q.Ψ t 0 1 * τ) := by
  have hF : q.flagFrame 0 = q.S 0 := by simp [flagFrame, q.identity, q.center]
  have he : q.flagFrame 0 1 0 = τ * q.flagFrame 0 0 0 := by
    rw [hF]
    exact hS.self_of_nhds
  have h₀ : q.flagFrame 0 0 0 ≠ 0 := by
    intro hz
    have hd : (q.flagFrame 0).det ≠ 0 := by rw [hF]; exact q.frame.flags.self_of_nhds.1
    exact hd (by simp [Matrix.det_fin_two, he, hz])
  have hΨ : (q.Ψ 0).det ≠ 0 := by simp [q.identity]
  have ha : ∀ i j, AnalyticAt ℂ (fun t => q.flagFrame t i j) 0 :=
    analytic_mul_frame (analytic_inverse_frame q.marking hΨ)
      (fun i j => (q.frame.analytic i j).comp_of_eq q.holomorphic q.center)
  have hh := hg.algebraic_ratio (i := (1, 0)) (j := (0, 0)) hτ
    (ha 1 0).continuousAt (ha 0 0).continuousAt h₀ he
  have hp : Tendsto q.p (𝓝 0) (𝓝 0) := by
    simpa only [q.center] using q.holomorphic.continuousAt.tendsto
  filter_upwards [hp.eventually hS, hh, (ha 0 0).continuousAt.eventually_ne h₀,
    (analytic_det_frame q.marking).continuousAt.eventually_ne hΨ] with t ht hh h₀ hdet
  have heq : q.S (q.p t) = q.Ψ t * q.flagFrame t := by
    rw [flagFrame, ← mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), one_mul]
  change q.flagFrame t 1 0 = τ * q.flagFrame t 0 0 at hh
  rw [heq, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two, hh] at ht
  apply mul_right_cancel₀ h₀
  linear_combination ht

/-- Consequently the range of the marking derivative preserves the line. -/
theorem tangent_preserves_algebraic_line (hτ : IsAlgebraic ℚ τ)
    (hS : ∀ᶠ t in 𝓝 0, q.S t 1 0 = τ * q.S t 0 0) (hg : RelationsPersist q.flagFrame)
    {T : Mat 2} (hT : T ∈ (tangentMap q.Ψ).range) :
    T 1 0 + T 1 1 * τ = τ * (T 0 0 + T 0 1 * τ) := by
  obtain ⟨v, rfl⟩ := hT
  let f := fun i t => q.Ψ t i 0 + q.Ψ t i 1 * τ
  have hf (i : Fin 2) := (q.marking i 0).differentiableAt.hasFDerivAt.add
    ((q.marking i 1).differentiableAt.hasFDerivAt.mul_const τ)
  have he : f 1 =ᶠ[𝓝 0] fun t => τ * f 0 t := q.preserves_algebraic_line hτ hS hg
  have hv := congrArg (fun g : Vec q.t →L[ℂ] ℂ => g v)
    ((hf 1).unique (((hf 0).const_mul τ).congr_of_eventuallyEq he))
  change tangent q.Ψ v 1 0 + tangent q.Ψ v 1 1 * τ =
    τ * (tangent q.Ψ v 0 0 + tangent q.Ψ v 0 1 * τ)
  simpa [tangent, mul_comm τ, add_mul] using hv

end Variation.MarkedGraph
end ZilberPink.Coordinates
