import ZilberPink.OrbitMoments

/-!
# Polynomial profiles on finite families of points

Scalar germs and coordinate functions act on profiles with analytic
weighted moments. Weierstrass division along each coordinate
represents a holomorphic germ on any one cluster by such a profile.
-/

namespace ZilberPink.ComplexGerms.OrbitSymmetric

open Coordinates Weierstrass Filter
open scoped Topology

variable {I : Type} [Fintype I] {k d : ℕ} {x : Vec k} {X : I → Vec k → Vec d}

private def Trace (X : I → Vec k → Vec d) (x : Vec k) (u : I → Vec k → ℂ) : Prop :=
  ∀ b, AnalyticAt ℂ (fun t => ∑ i, u i t * monomial b (X i t)) x

/-- Profiles preserving the analyticity of all mixed moments. -/
def profiles (X : I → Vec k → Vec d) (x : Vec k) : Subring (I → Vec k → ℂ) where
  carrier := {v | ∀ u, Trace X x u → Trace X x (v * u)}
  zero_mem' _ _ b := by simp only [zero_mul, Pi.zero_apply, Finset.sum_const_zero]; exact analyticAt_const
  one_mem' _ hu := by rwa [one_mul]
  mul_mem' hv hw u hu := by rw [mul_assoc]; exact hv _ (hw u hu)
  add_mem' hv hw u hu b := by
    rw [add_mul]
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
    exact (hv u hu b).add (hw u hu b)
  neg_mem' hv u hu b := by
    rw [neg_mul]
    simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    exact (hv u hu b).neg

theorem scalar_mem {f : Vec k → ℂ} (hf : AnalyticAt ℂ f x) : (fun _ : I => f) ∈ profiles X x := by
  intro u hu b
  simp only [Pi.mul_apply, mul_assoc, ← Finset.mul_sum]
  exact hf.fun_mul (hu b)

theorem coordinate_mem (j : Fin d) : (fun i t => X i t j) ∈ profiles X x := by
  intro u hu b
  have he (i : I) (t : Vec k) : (X i t j * u i t) * monomial b (X i t) =
      u i t * monomial (Function.update b j (b j + 1)) (X i t) := by
    rw [monomial_update, monomial_eq b _ j, pow_succ']
    ring
  simp only [Pi.mul_apply, he]
  exact hu _

theorem BoundedMoments.analytic_sum (hm : BoundedMoments X x) {u : I → Vec k → ℂ}
    (hu : u ∈ profiles X x) : AnalyticAt ℂ (fun t => ∑ i, u i t) x := by
  have h₁ : Trace X x 1 := fun b => by simpa only [Pi.one_apply, one_mul] using hm.analytic_moment b
  simpa only [mul_one, monomial, Pi.zero_apply, pow_zero, Finset.prod_const_one] using hu 1 h₁ 0

theorem lower_mem {m : ℕ} {c : Fin m → I → Vec k → ℂ} (hc : ∀ l, c l ∈ profiles X x)
    {v : I → Vec k → ℂ} (hv : v ∈ profiles X x) :
    (fun i t => lower (fun l => c l i t) (v i t)) ∈ profiles X x := by
  have he : (fun i t => lower (fun l => c l i t) (v i t)) = ∑ l : Fin m, c l * v ^ (l : ℕ) := by
    funext i t
    simp only [lower, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply]
  rw [he]
  exact (profiles X x).sum_mem fun l _ => (profiles X x).mul_mem (hc l) ((profiles X x).pow_mem hv _)

private theorem remainder {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {x : E} {z : ℂ} {m : ℕ} {c : E → Vec m} (hc : AnalyticAt ℂ c x) (h₀ : c x = 0)
    {f : E × ℂ → ℂ} (hf : AnalyticAt ℂ f (x, z)) :
    ∃ R : E → Vec m, AnalyticAt ℂ R x ∧
      ∀ᶠ t in 𝓝 x, ∀ w, monic (c t) (w - z) = 0 → f (t, w) = lower (R t) (w - z) := by
  let e := (Module.finBasis ℂ E).equivFun.toContinuousLinearEquiv
  have hC : AnalyticAt ℂ (c ∘ e.symm) (e x) := hc.comp_of_eq (e.symm.analyticAt _) (e.symm_apply_apply _)
  have hA : AnalyticAt ℂ (fun t : Vec (Module.finrank ℂ E) × ℂ => (e.symm t.1, t.2)) (e x, z) :=
    ((e.symm.analyticAt _).comp analyticAt_fst).prod analyticAt_snd
  obtain ⟨r, hr, he⟩ := remainder_at hC (by simpa only [Function.comp_apply, e.symm_apply_apply] using h₀)
    (hf.comp_of_eq hA (by simp))
  refine ⟨r ∘ e, hr.comp (e.analyticAt _), ?_⟩
  filter_upwards [(e.continuous.tendsto x).eventually he] with t ht w hw
  simp only [Function.comp_apply, e.symm_apply_apply] at ht
  simpa only [add_sub_cancel, Function.comp_apply] using ht (w - z) hw

/-- Interpolate a holomorphic germ on the sheets with the
specified central value. Coordinates outside the chosen list
need not be inserted into the germ. -/
theorem BoundedMoments.exists_profile (hm : BoundedMoments X x) (hX : ∀ i, ContinuousAt (X i) x)
    (y : Vec d) {n : ℕ} (j : Fin n → Fin d) {F : Vec k × Vec n → ℂ}
    (hF : AnalyticAt ℂ F (x, y ∘ j)) :
    ∃ f ∈ profiles X x, ∀ i, X i x = y → ∀ᶠ t in 𝓝 x, f i t = F (t, X i t ∘ j) := by
  induction n with
  | zero =>
    have ha : AnalyticAt ℂ (fun t => F (t, y ∘ j)) x := hF.comp_of_eq (analyticAt_id.prod analyticAt_const) rfl
    exact ⟨_, scalar_mem ha, fun i _ => Eventually.of_forall fun t =>
      congrArg (fun v => F (t, v)) (Subsingleton.elim _ _)⟩
  | succ n ih =>
    let u := Fin.tail j
    let z := y (j 0)
    obtain ⟨m, c, hc, h₀, he⟩ := hm.exists_axis hX (j 0) z
    let p := (x, y ∘ u)
    let T := fun v : (Vec k × Vec n) × ℂ => (v.1.1, (Fin.cons v.2 v.1.2 : Vec (n + 1)))
    have hT : AnalyticAt ℂ T (p, z) := by
      refine (analyticAt_fst.comp analyticAt_fst).prod (AnalyticAt.pi (Fin.cases analyticAt_snd ?_))
      intro l
      exact analyticAt_pi_iff.mp (analyticAt_snd.comp analyticAt_fst) l
    have hj (v : Vec d) : Fin.cons (v (j 0)) (v ∘ u) = v ∘ j := Fin.cons_self_tail (v ∘ j)
    have hp : T (p, z) = (x, y ∘ j) := congrArg (x, ·) (hj y)
    have hC : AnalyticAt ℂ (fun v : Vec k × Vec n => c v.1) p := hc.comp_of_eq analyticAt_fst rfl
    obtain ⟨r, hr, heq⟩ := remainder hC h₀ (hF.comp_of_eq hT hp)
    choose g hg he' using fun l => ih u (analyticAt_pi_iff.mp hr l)
    have hv : (fun i t => X i t (j 0) - z) ∈ profiles X x :=
      (profiles X x).sub_mem (coordinate_mem _) (scalar_mem analyticAt_const)
    refine ⟨_, lower_mem hg hv, fun i hi => ?_⟩
    have ht : Tendsto (fun t => (t, X i t ∘ u)) (𝓝 x) (𝓝 p) := by
      have h : ContinuousAt (fun t => (t, X i t ∘ u)) x :=
        continuousAt_id.prodMk (continuousAt_pi.mpr fun l => (continuous_apply (u l)).continuousAt.comp (hX i))
      simpa only [hi] using h.tendsto
    filter_upwards [ht.eventually heq, he i (congrFun hi (j 0)), eventually_all.mpr (fun l => he' l i hi)]
      with t h₁ h₂ h₃
    have h : F (t, Fin.cons (X i t (j 0)) (X i t ∘ u)) = lower (r (t, X i t ∘ u)) (X i t (j 0) - z) :=
      h₁ _ h₂
    rw [hj] at h
    exact (congrArg (fun c => lower c (X i t (j 0) - z)) (funext h₃)).trans h.symm

end ZilberPink.ComplexGerms.OrbitSymmetric
