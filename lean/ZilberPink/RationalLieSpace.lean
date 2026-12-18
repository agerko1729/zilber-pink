import ZilberPink.FlagRankClosure
import ZilberPink.LieFlow
import ZilberPink.RealArc
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Rationality of the Lie space defined by arcs

Compare the exponential curves of a matrix and its image under a
field automorphism at first order. Polynomial operations over the
integers preserve the comparison, in particular the action on an
integral line detector. The group law integrates the infinitesimal
line condition on the second curve. No continuity of the field
automorphism is needed.
-/

namespace ZilberPink.Coordinates

open Tensor

variable {r : ℕ} {G : Set (Mat r)}

section Flow

open scoped Matrix.Norms.Frobenius

private noncomputable def expFlow (X : Mat r) (t : ℝ) : Mat r :=
  NormedSpace.exp (t • X)

private theorem expFlow_zero (X : Mat r) : expFlow X 0 = 1 := by simp [expFlow]

private theorem expFlow_add (X : Mat r) (s t : ℝ) :
    expFlow X (s + t) = expFlow X s * expFlow X t := by
  rw [expFlow, add_smul]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl X).smul_left s).smul_right t)

private theorem expFlow_deriv (X : Mat r) (i j : Fin r) :
    HasDerivAt (fun t => expFlow X t i j) (X i j) 0 := by
  have h : HasDerivAt (expFlow X) X 0 := by
    simpa [expFlow] using hasDerivAt_exp_smul_const X (0 : ℝ)
  let p := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
  exact p.hasFDerivAt.comp_hasDerivAt 0 h

private theorem expFlow_analytic (X : Mat r) (i j : Fin r) :
    AnalyticAt ℝ (fun t => expFlow X t i j) 0 := by
  have h : AnalyticAt ℝ (fun t : ℝ => t • X) 0 := analyticAt_id.fun_smul analyticAt_const
  let p := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
  exact (p.analyticAt _).comp ((NormedSpace.exp_analytic _).comp h)

end Flow

private def FirstOrder (σ : ℂ ≃+* ℂ) (f g : ℝ → ℂ) : Prop :=
  g 0 = σ (f 0) ∧ ∃ z, HasDerivAt f z 0 ∧ HasDerivAt g (σ z) 0

namespace FirstOrder

variable {σ : ℂ ≃+* ℂ} {f g u v : ℝ → ℂ}

private theorem const {c : ℂ} (hc : σ c = c) : FirstOrder σ (fun _ => c) (fun _ => c) :=
  ⟨hc.symm, 0, hasDerivAt_const _ _, by rw [map_zero]; exact hasDerivAt_const _ _⟩

private theorem add (h : FirstOrder σ f g) (h' : FirstOrder σ u v) :
    FirstOrder σ (fun t => f t + u t) (fun t => g t + v t) := by
  obtain ⟨he, x, hx, hx'⟩ := h
  obtain ⟨he', y, hy, hy'⟩ := h'
  exact ⟨by simp only [he, he', map_add], x + y, hx.fun_add hy, by
    rw [map_add]; exact hx'.fun_add hy'⟩

private theorem mul (h : FirstOrder σ f g) (h' : FirstOrder σ u v) :
    FirstOrder σ (fun t => f t * u t) (fun t => g t * v t) := by
  obtain ⟨he, x, hx, hx'⟩ := h
  obtain ⟨he', y, hy, hy'⟩ := h'
  exact ⟨by simp only [he, he', map_mul], _, hx.fun_mul hy, by
    rw [map_add, map_mul, map_mul, ← he, ← he']; exact hx'.fun_mul hy'⟩

private theorem sum {I : Type*} (s : Finset I) {f g : I → ℝ → ℂ}
    (h : ∀ i, FirstOrder σ (f i) (g i)) :
    FirstOrder σ (fun t => ∑ i ∈ s, f i t) (fun t => ∑ i ∈ s, g i t) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using const (map_zero σ)
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (h i).add ih

private theorem prod {I : Type*} (s : Finset I) {f g : I → ℝ → ℂ}
    (h : ∀ i, FirstOrder σ (f i) (g i)) :
    FirstOrder σ (fun t => ∏ i ∈ s, f i t) (fun t => ∏ i ∈ s, g i t) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using const (map_one σ)
  | insert i s hi ih => simpa only [Finset.prod_insert hi] using (h i).mul ih

end FirstOrder

private theorem fixed_detector (D : LineDetector G) (σ : ℂ ≃+* ℂ)
    (i : Word r D.m D.k) : σ (D.v i) = D.v i := by
  obtain ⟨z, hz⟩ := D.integral i
  rw [← hz, map_intCast]

private theorem detector_firstOrder (D : LineDetector G) (σ : ℂ ≃+* ℂ) (X : Mat r)
    (i : Word r D.m D.k) :
    FirstOrder σ (fun t => (rho D.m D.k (expFlow X t)).mulVec D.v i)
      (fun t => (rho D.m D.k (expFlow (X.map σ) t)).mulVec D.v i) := by
  have hp (p q : Option (Fin r)) :
      FirstOrder σ (fun t => pad (expFlow X t) p q)
        (fun t => pad (expFlow (X.map σ) t) p q) := by
    cases p <;> cases q
    · exact FirstOrder.const (map_one σ)
    · exact FirstOrder.const (map_zero σ)
    · exact FirstOrder.const (map_zero σ)
    · rename_i p q
      refine ⟨?_, X p q, expFlow_deriv X p q, expFlow_deriv (X.map σ) p q⟩
      simp only [expFlow_zero, pad, Matrix.one_apply]
      split <;> simp
  apply FirstOrder.sum Finset.univ
  intro j
  apply FirstOrder.mul _ (FirstOrder.const (fixed_detector D σ j))
  unfold rho Plucker.power
  apply FirstOrder.prod Finset.univ
  intro l
  unfold Stack.block
  split
  · exact FirstOrder.prod _ fun _ => hp _ _
  · exact FirstOrder.const (map_zero σ)

/-- Field automorphisms preserve the Lie space of a rational group,
even though they need not preserve holomorphic arcs. -/
theorem RationalGroup.map_mem_lie (hG : RationalGroup G) (σ : ℂ ≃+* ℂ) {X : Mat r}
    (hX : X ∈ lieSpace hG) : X.map σ ∈ lieSpace hG := by
  obtain ⟨D⟩ := exists_lineDetector hG
  have hd (Y : Mat r) : (fun i j => deriv (fun t => expFlow Y t i j) 0) = Y :=
    Matrix.ext fun i j => (expFlow_deriv Y i j).deriv
  have h : (fun i j => deriv (fun t => expFlow X t i j) 0) ∈ lie G := by
    rw [hd]
    exact hX
  obtain ⟨c, hc⟩ := D.hasDerivAt_of_lie (expFlow_zero X)
    (fun i j => (expFlow_deriv X i j).differentiableAt) h
  let Y := X.map σ
  have hc' (i : Word r D.m D.k) :
      HasDerivAt (fun t => (rho D.m D.k (expFlow Y t)).mulVec D.v i) (σ c * D.v i) 0 := by
    obtain ⟨_, z, hz, hz'⟩ := detector_firstOrder D σ X i
    rw [hz.unique (hc i), map_mul, fixed_detector] at hz'
    exact hz'
  have hm (t : ℝ) : expFlow Y t ∈ G := by
    have hi : expFlow Y (-t) * expFlow Y t = 1 := by
      rw [← expFlow_add, neg_add_cancel, expFlow_zero]
    apply (D.detects _).mpr
    refine ⟨Matrix.det_ne_zero_of_left_inverse hi, Complex.exp ((t : ℂ) * σ c),
      Complex.exp_ne_zero _, ?_⟩
    exact flow_eigenvector (fun t => rho D.m D.k (expFlow Y t))
      (by simp only [expFlow_zero, rho_one]) (fun s t => by simp only [expFlow_add, rho_mul])
      D.v (σ c) hc' t
  have hh := hG.real_deriv_mem_lie (expFlow_zero Y) (Filter.Eventually.of_forall hm)
    (expFlow_analytic Y)
  rw [hd] at hh
  exact hh

/-- An integral list which is a basis over the complex numbers. -/
theorem RationalGroup.integral_lie_basis (hG : RationalGroup G) :
    ∃ n : ℕ, ∃ b : Fin n → Mat r, LinearIndependent ℂ b ∧
      Submodule.span ℂ (Set.range b) = lieSpace hG ∧ ∀ i, FixedSpan.Integral (b i) :=
  FixedSpan.integral_basis (lieSpace hG) fun σ _ h => hG.map_mem_lie σ h

/-- The orbit rank bound for a rational group is given by finitely
many integral polynomial equations in the frame entries. -/
theorem RationalGroup.integral_rank_equations (hG : RationalGroup G) (a : Fin r → ℤ) (k : ℤ) :
    ∃ E : Finset (MvPolynomial (Fin r × Fin r) ℤ), ∀ B : Mat r, B.det ≠ 0 →
      (Filtered.rank (parabolicSpace a B) (lieSpace hG) ≤ k ↔
        ∀ p ∈ E, MvPolynomial.eval₂ (Int.castRingHom ℂ) (fun ij => B ij.1 ij.2) p = 0) := by
  obtain ⟨n, b, _, hb, hi⟩ := hG.integral_lie_basis
  choose A hA using fun t i j => hi t i j
  let T : Fin n → Matrix (Fin r) (Fin r) ℤ := A
  have he : (fun t => (T t).map (Int.castRingHom ℂ)) = b :=
    funext fun t => Matrix.ext (hA t)
  refine ⟨filteredRankEquations a T k, fun B hB => ?_⟩
  rw [← hb, ← he]
  exact filtered_rank_le_iff_equations a (Int.castRingHom ℂ) T hB k

/-- The rank at any invertible frame is invariant under field automorphisms. -/
theorem RationalGroup.rank_map (hG : RationalGroup G) (a : Fin r → ℤ)
    (σ : ℂ ≃+* ℂ) {B : Mat r} (hB : B.det ≠ 0) :
    Filtered.rank (parabolicSpace a (B.map σ)) (lieSpace hG) =
      Filtered.rank (parabolicSpace a B) (lieSpace hG) := by
  have hB' : (B.map σ).det ≠ 0 := by
    change (σ.mapMatrix B).det ≠ 0
    rw [← σ.map_det]
    simpa using hB
  have he : σ.toRingHom.comp (Int.castRingHom ℂ) = Int.castRingHom ℂ := by ext; simp
  have hr (k : ℤ) :
      Filtered.rank (parabolicSpace a (B.map σ)) (lieSpace hG) ≤ k ↔
        Filtered.rank (parabolicSpace a B) (lieSpace hG) ≤ k := by
    obtain ⟨E, hE⟩ := hG.integral_rank_equations a k
    rw [hE _ hB', hE _ hB]
    refine forall₂_congr fun p _ => ?_
    have hp := MvPolynomial.eval₂_comp_left σ.toRingHom (Int.castRingHom ℂ)
      (fun ij : Fin r × Fin r => B ij.1 ij.2) p
    rw [he] at hp
    change σ (MvPolynomial.eval₂ _ _ p) =
      MvPolynomial.eval₂ _ (fun ij => B.map σ ij.1 ij.2) p at hp
    rw [← hp]
    exact map_eq_zero σ
  exact le_antisymm ((hr _).mpr le_rfl) ((hr _).mp le_rfl)

end ZilberPink.Coordinates
