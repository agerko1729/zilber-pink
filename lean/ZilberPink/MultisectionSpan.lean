import ZilberPink.AAFLoopSpan
import ZilberPink.AAIPi

/-!
# The span of a fixed power of the loop matrices

This rational Hodge subspace contains the Lie algebra
of algebraic monodromy for every positive exponent.
-/

namespace ZilberPink.Coordinates.Variation

open Set MatrixWords Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r) (z : A.X) (d : ℕ)

def powerSpan : Submodule ℂ (Mat r) :=
  Submodule.span ℂ (range fun g : A.M.Loops z => V.piMatrices (A.M.point z) (g^d))

theorem power_mem (g : A.M.Loops z) : V.piMatrices (A.M.point z) (g^d) ∈ V.powerSpan z d :=
  Submodule.subset_span (mem_range_self g)

theorem rational_powerSpan : RationalSpace (V.powerSpan z d) := by
  intro σ T ht
  induction ht using Submodule.span_induction with
  | mem T ht =>
    obtain ⟨g,rfl⟩ := ht
    have he : (V.piMatrices (A.M.point z) (g^d)).map σ = V.piMatrices (A.M.point z) (g^d) := by
      rw [← V.integerPiMatrices_cast]
      ext i j
      exact map_intCast σ _
    rw [he]
    exact V.power_mem z d g
  | zero => simp
  | add X Y _ _ hx hy =>
    rw [show (X+Y).map σ = X.map σ + Y.map σ by ext; simp]
    exact (V.powerSpan z d).add_mem hx hy
  | smul c X _ hx =>
    rw [show (c • X).map σ = σ c • X.map σ by ext; simp]
    exact (V.powerSpan z d).smul_mem _ hx

theorem algebraic_power_mem {T : Mat r} (ht : T ∈ V.algebraicMonodromy z) : T^d ∈ V.powerSpan z d := by
  apply affine_mem_span
  intro p hp
  let F := FrameRegular.eval_polynomial (fun ij : Fin r × Fin r => FrameRegular.matrix_pow d ij.1 ij.2) p
  refine F.zero_of_mem_closure ?_ ?_ ht
  · rintro _ ⟨e,_,rfl⟩
    exact e.det_left_ne_zero
  rintro _ ⟨_,⟨γ,rfl⟩,rfl⟩
  exact hp _ ⟨.fromPath (Path.Homotopic.Quotient.mk γ),map_pow _ _ _⟩

theorem lie_le_powerSpan (hd : d ≠ 0) : lieSpace (V.rational_algebraicMonodromy z) ≤ V.powerSpan z d := by
  intro X hX
  have hm (t : ℝ) : expFlow X t ∈ V.powerSpan z d := by
    have hp := V.algebraic_power_mem z d ((V.rational_algebraicMonodromy z).expFlow_mem hX (t/(d : ℝ)))
    have he : d • ((t / (d : ℝ)) • X) = t • X := by
      rw [← Nat.cast_smul_eq_nsmul ℝ,smul_smul,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hd)]
    simpa only [expFlow,← Matrix.exp_nsmul,he] using hp
  have ht : HasDerivAt (expFlow X) X 0 :=
    hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mpr fun j => expFlow_deriv X i j
  apply (V.powerSpan z d).closed_of_finiteDimensional.mem_of_tendsto ht.tendsto_slope
  exact Eventually.of_forall fun t => ((V.powerSpan z d).restrictScalars ℝ).smul_mem _
    ((V.powerSpan z d).sub_mem (hm t) (hm 0))

private theorem conjugate_pow {T : Mat r} (ht : T.det ≠ 0) (B : Mat r) (d : ℕ) :
    T * B^d * T⁻¹ = (T * B * T⁻¹)^d := by
  have hu := isUnit_iff_ne_zero.mpr ht
  induction d with
  | zero => rw [pow_zero,pow_zero,mul_one,T.mul_nonsing_inv hu]
  | succ n ih =>
    rw [pow_succ,pow_succ,← ih]
    simp only [mul_assoc,T.nonsing_inv_mul_cancel_left _ hu]

theorem normalizes_powerSpan {T : Mat r} (ht : T ∈ groupNormalizer (V.algebraicMonodromy z)) :
    T ∈ normalizer (V.powerSpan z d) := by
  refine ⟨ht.1,fun X hx => ?_⟩
  induction hx using Submodule.span_induction with
  | mem X hx =>
    obtain ⟨g,rfl⟩ := hx
    change T * V.piMatrices (A.M.point z) (g^d) * T⁻¹ ∈ _
    rw [map_pow,conjugate_pow ht.1]
    apply V.algebraic_power_mem z d
    apply ht.2
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
    subst g
    exact mem_matrixClosure _ ⟨γ,rfl⟩
  | zero => simp
  | add X Y _ _ hx hy =>
    rw [mul_add,add_mul]
    exact (V.powerSpan z d).add_mem hx hy
  | smul c X _ hx =>
    rw [mul_smul_comm,smul_mul_assoc]
    exact (V.powerSpan z d).smul_mem c hx

theorem exists_power_subsystem : ∃ (s : ℕ) (E : IntegralEmbedding (r*r) s),
    E.space = EndHodge.subspace (V.powerSpan z d) ∧ Nonempty ((V.based A.smooth z).endomorphisms.Subsystem E) := by
  apply V.exists_matrixSubsystem A.smooth z _ (V.rational_powerSpan z d)
  · exact fun T ht => (V.normalizes_powerSpan z d (V.normalMonodromy_smooth A.smooth z ht)).2
  intro e he
  let H := V.rational_algebraicMonodromy z
  have h : e.l ∈ V.algebraicMonodromy z := mem_matrixClosure _ he
  have hh := (V.normalizes_powerSpan z d ⟨e.det_left_ne_zero,fun _ hx => H.mul_mem _ (H.mul_mem _ h _ hx) _ (H.inv_mem h)⟩).2
  rw [Matrix.inv_eq_right_inv e.lv] at hh
  exact hh

end
end ZilberPink.Coordinates.Variation
