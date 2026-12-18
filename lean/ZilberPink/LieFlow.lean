import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring
import ZilberPink.Detector

/-!
# One-parameter subgroups tangent to a rational group

Use the tensor line with stabilizer the given group. At the identity
the flow and a holomorphic arc in the group have the same velocity.
They therefore give the same derivative on the tensor line, which
is a scalar multiple of the generator. The group law transports
this derivative to all real parameters. A scalar differential
equation shows that the entire flow preserves the line.
-/

namespace ZilberPink.Coordinates

open Filter Tensor
open scoped Topology

variable {r : ℕ} {G : Set (Mat r)}

private def entries (M : Mat r) (s : Fin r × Fin r) : ℂ := M s.1 s.2

private def unpack (u : Fin r × Fin r → ℂ) : Mat r := fun i j => u (i, j)

private theorem unpack_entries (M : Mat r) : unpack (entries M) = M := rfl

private noncomputable def component (d : LineDetector G) (i : Word r d.m d.k)
    (u : Fin r × Fin r → ℂ) : ℂ :=
  (rho d.m d.k (unpack u)).mulVec d.v i

private theorem component_analytic (d : LineDetector G) (i : Word r d.m d.k)
    (x : Fin r × Fin r → ℂ) : AnalyticAt ℝ (component d i) x := by
  have hp (p q : Option (Fin r)) : AnalyticAt ℝ (fun u => pad (unpack u) p q) x := by
    cases p <;> cases q
    · exact analyticAt_const
    · exact analyticAt_const
    · exact analyticAt_const
    · exact analyticAt_pi_iff.mp analyticAt_id _
  change AnalyticAt ℝ (fun u => ∑ j, rho d.m d.k (unpack u) i j * d.v j) x
  apply Finset.analyticAt_fun_sum
  intro j _
  apply AnalyticAt.fun_mul _ analyticAt_const
  unfold rho Plucker.power
  apply Finset.analyticAt_fun_prod
  intro l _
  unfold Stack.block
  split
  · exact Finset.analyticAt_fun_prod _ fun n _ => hp _ _
  · exact analyticAt_const

private theorem component_derivative (d : LineDetector G) {f : ℝ → Mat r} {X : Mat r}
    (h₀ : f 0 = 1) (hf : ∀ i j, HasDerivAt (fun t => f t i j) (X i j) 0)
    (i : Word r d.m d.k) :
    HasDerivAt (fun t => (rho d.m d.k (f t)).mulVec d.v i)
      (fderiv ℝ (component d i) (entries 1) (entries X)) 0 := by
  have hd : HasDerivAt (entries ∘ f) (entries X) 0 :=
    hasDerivAt_pi.mpr fun s => hf s.1 s.2
  have he : component d i ∘ (entries ∘ f) = fun t => (rho d.m d.k (f t)).mulVec d.v i := by
    funext t
    simp only [Function.comp_apply, component, unpack_entries]
  rw [← he]
  exact (component_analytic d i (entries 1)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 hd (congrArg entries h₀.symm)

/-- The infinitesimal action on the detecting vector is scalar.
Only the derivative at zero of the real arc is used. -/
theorem Tensor.LineDetector.hasDerivAt_of_lie (d : LineDetector G) {g : ℝ → Mat r}
    (h₀ : g 0 = 1) (hd : ∀ i j, DifferentiableAt ℝ (fun t => g t i j) 0)
    (ht : (fun i j => deriv (fun t => g t i j) 0) ∈ lie G) :
    ∃ c : ℂ, ∀ i, HasDerivAt (fun t => (rho d.m d.k (g t)).mulVec d.v i) (c * d.v i) 0 := by
  let X : Mat r := fun i j => deriv (fun t => g t i j) 0
  let u := fun i => fderiv ℝ (component d i) (entries 1) (entries X)
  obtain ⟨f, hf₀, hfG, hf⟩ := ht
  let b := fun t : ℝ => f (t : ℂ)
  have hb₀ : b 0 = 1 := by simpa [b] using hf₀
  have hbd (i j) : HasDerivAt (fun t => b t i j) (X i j) 0 := by
    have he : HasDerivAt (fun z => f z i j) (X i j) ((0 : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_zero, (hf i j).2] using (hf i j).1.differentiableAt.hasDerivAt
    exact he.comp_ofReal
  have hbG : ∀ᶠ t in 𝓝 (0 : ℝ), b t ∈ G := by
    have h : Tendsto Complex.ofReal (𝓝 0) (𝓝 0) := by
      simpa using Complex.continuous_ofReal.tendsto 0
    exact h.eventually hfG
  let V := fun t => (rho d.m d.k (b t)).mulVec d.v
  have hv (i) : HasDerivAt (fun t => V t i) (u i) 0 :=
    component_derivative d hb₀ hbd i
  obtain ⟨j, hj⟩ : ∃ j, d.v j ≠ 0 := by
    by_contra! h
    exact d.ne (funext h)
  refine ⟨u j / d.v j, fun i => ?_⟩
  have he : (fun t => V t i * d.v j) =ᶠ[𝓝 0] (fun t => V t j * d.v i) := by
    filter_upwards [hbG] with t h
    obtain ⟨a, _, ha⟩ := ((d.detects (b t)).mp h).2
    change V t = a • d.v at ha
    rw [ha]
    exact mul_right_comm _ _ _
  have hu : u i * d.v j = u j * d.v i :=
    (((hv i).mul_const _).congr_of_eventuallyEq he.symm).unique ((hv j).mul_const _)
  rw [div_mul_eq_mul_div, ← hu, mul_div_cancel_right₀ _ hj]
  exact component_derivative d h₀ (fun p q => (hd p q).hasDerivAt) i

private theorem exp_solves (c : ℂ) (f : ℝ → ℂ) (h : ∀ t, HasDerivAt f (c * f t) t) (x : ℝ) :
    f x = Complex.exp ((x : ℂ) * c) * f 0 := by
  let u := fun t : ℝ => Complex.exp ((t : ℂ) * -c)
  have he (t : ℝ) : HasDerivAt u (u t * -c) t := by
    simpa only [u, id_eq, one_mul] using
      (((hasDerivAt_id (t : ℂ)).mul_const (-c)).cexp).comp_ofReal
  have hd (t : ℝ) : HasDerivAt (fun y => u y * f y) 0 t := by
    have ht := (he t).fun_mul (h t)
    rw [show u t * -c * f t + u t * (c * f t) = 0 by ring] at ht
    exact ht
  have hc := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt)
    (fun t => (hd t).deriv) x 0
  have hx : u x * f x = f 0 := by
    simpa only [u, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] using hc
  rw [← hx, ← mul_assoc, show u x = Complex.exp ((x : ℂ) * -c) from rfl,
    ← Complex.exp_add, mul_neg, add_neg_cancel, Complex.exp_zero, one_mul]

/-- The group law propagates an infinitesimal eigenvector at zero
to an eigenvector of the entire one-parameter group. -/
theorem flow_eigenvector {I : Type*} [Fintype I] [DecidableEq I] (A : ℝ → Matrix I I ℂ)
    (h₀ : A 0 = 1) (hm : ∀ x y, A (x + y) = A x * A y) (v : I → ℂ) (c : ℂ)
    (hd : ∀ i, HasDerivAt (fun t => (A t).mulVec v i) (c * v i) 0) (x : ℝ) :
    (A x).mulVec v = Complex.exp ((x : ℂ) * c) • v := by
  let f := fun t => (A t).mulVec v
  have hf (i : I) (t : ℝ) : HasDerivAt (fun y => f y i) (c * f t i) t := by
    have hh (y : ℝ) : f (t + y) i = ∑ j, A t i j * f y j := by
      unfold f
      rw [hm, ← Matrix.mulVec_mulVec]
      rfl
    have he : c * f t i = ∑ j, A t i j * (c * v j) := by
      change c * (∑ j, A t i j * v j) = _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
    have hs : HasDerivAt (fun y => f (t + y) i) (c * f t i) 0 := by
      simp_rw [hh, he]
      exact HasDerivAt.fun_sum fun j _ => (hd j).const_mul (A t i j)
    simpa [Function.comp_def] using hs.scomp_of_eq t ((hasDerivAt_id t).sub_const t) (sub_self t).symm
  funext i
  simpa only [f, h₀, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] using
    exp_solves c (fun y => f y i) (hf i) x

/-- A real one-parameter subgroup belongs to the rational group if
its velocity at zero is a holomorphic arc tangent of that group. -/
theorem RationalGroup.mem_of_flow (hG : RationalGroup G) {g : ℝ → Mat r}
    (h₀ : g 0 = 1) (hm : ∀ x y, g (x + y) = g x * g y)
    (hd : ∀ i j, DifferentiableAt ℝ (fun t => g t i j) 0)
    (ht : (fun i j => deriv (fun t => g t i j) 0) ∈ lie G) (x : ℝ) : g x ∈ G := by
  obtain ⟨d⟩ := exists_lineDetector hG
  obtain ⟨c, hc⟩ := d.hasDerivAt_of_lie h₀ hd ht
  have hi : g (-x) * g x = 1 := by rw [← hm, neg_add_cancel, h₀]
  apply (d.detects (g x)).mpr
  refine ⟨Matrix.det_ne_zero_of_left_inverse hi, Complex.exp ((x : ℂ) * c),
    Complex.exp_ne_zero _, ?_⟩
  exact flow_eigenvector (fun t => rho d.m d.k (g t)) (by simp only [h₀, rho_one])
    (fun t s => by simp only [hm, rho_mul]) d.v c hc x

end ZilberPink.Coordinates
