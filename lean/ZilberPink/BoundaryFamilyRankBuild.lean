import ZilberPink.BoundaryFamilyRankProfile
import ZilberPink.BoundaryFamilyRankTest

/-! Normalized split presentations supply all arithmetic end data,
at the moving deleted points and at infinity. -/

namespace ZilberPink.Fuchsian.BoundaryFamily.SplitProfile

open Matrix Filter Set Coordinates PlaneFlag PlaneVariation LogDegree ArithmeticKernel PathCover Infinitesimal DiskFlow
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {n h r l : ℕ} {v : Vec h} {C : Specialization.Chart v n} {H : Data (Vec n) r}
  {P : Finset ℂ} {F : Vec n × ℂ → Mat r} {d : Fin r → ℤ} (D : SplitProfile C H P F d l)
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → Vec n} {s : E}
  (hf : AnalyticAt ℂ f s) (h₀ : f s = 0) (a : Fin r → ℤ)

theorem finite_end (i : {t // t ∈ P}) :
    Nonempty (ArithmeticEnd C f (H.reparam f) s ((D.motion.reparam hf h₀).chart (some i)) a (reparam f F)) := by
  let p : Pole P := some i
  let U := D.motion.reparam hf h₀
  let g := U.chart p
  let j := D.index i
  let A := fun t : ℂ × E => p.scale • H.coeff (f t.2) (g t.2 t.1)
  have ht : Tendsto f (𝓝 s) (𝓝 0) := h₀ ▸ hf.continuousAt.tendsto
  have hb := ht.eventually D.fibers
  have ha : ∀ᶠ y in 𝓝 s, AtZero (fun z => A (z,y)) (D.finiteMatrix j (f y)) := by
    filter_upwards [hb] with y hy
    have hz : D.u (f y) j ∈ D.points (f y) := Finset.mem_image_of_mem _ (Finset.mem_univ j)
    rw [D.finite_eq j hy.2.1]
    exact (finite_residue hy.2.2.2.1 hz (hy.2.2.2.2.2.finite _ hz)).rescale p.scale_ne
  have he (y) (t) : pull (g y) ((H.reparam f).coeff y) t = A (t,y) := by
    have hd : HasDerivAt (g y) p.scale t := by
      exact (((hasDerivAt_id t).const_mul p.scale).const_add (D.u (f y) j)).congr_deriv (mul_one _)
    rw [pull,hd.deriv]
    rfl
  let K : Normal (H.reparam f) s g := ⟨fun _ => 1,A,D.finiteMatrix j ∘ f,
    ha.mono fun _ h => h.1,ha.mono fun _ h => h.2,by
      refine Eventually.of_forall fun t _ => ⟨by simp,analyticAt_const,?_⟩
      unfold Between
      simp only [he,mul_one,one_mul,sub_self]
      exact hasDerivAt_const _ _⟩
  refine ⟨K,D.finiteMatrix j,D.regular_finite j,Eventually.of_forall fun _ => rfl,
    p.scale,p.scale_ne,fun y => shiftPoly (D.filtered y) (D.u y j),D.flag.shift (D.pos j),?_⟩
  filter_upwards [U.endMap p,(continuous_snd.tendsto ((0:ℂ),s)).eventually hb] with t ht hy hn
  change (evaluate (shiftPoly (D.filtered (f t.2)) (D.u (f t.2) j)) (p.scale*t.1)).det ≠ 0 ∧ _
  have hv : evaluate (shiftPoly (D.filtered (f t.2)) (D.u (f t.2) j)) (p.scale*t.1) =
      F (f t.2,g t.2 t.1) := by rw [eval_shiftPoly,D.value];rfl
  refine ⟨hv.symm ▸ hy.2.2.1 _ (ht hn).2,fun k => ?_⟩
  change step a (evaluate (shiftPoly _ _) _) k = step a (1 * F (f t.2,g t.2 t.1)) k
  rw [one_mul,hv]

theorem infinite_end :
    Nonempty (ArithmeticEnd C f (H.reparam f) s ((D.motion.reparam hf h₀).chart none) a (reparam f F)) := by
  let p : Pole P := none
  let U := D.motion.reparam hf h₀
  let g := U.chart p
  let A := fun t : ℂ × E => p.scale • endSystem d (H.coeff (f t.2)) (p.scale*t.1)
  let B := fun t : ℂ × E => scale d (p.scale*t.1)
  have ht : Tendsto f (𝓝 s) (𝓝 0) := h₀ ▸ hf.continuousAt.tendsto
  have hb := ht.eventually D.fibers
  have ha : ∀ᶠ y in 𝓝 s, AtZero (fun z => A (z,y)) (D.lastMatrix (f y)) := by
    filter_upwards [hb] with y hy
    have hz : (D.points (f y)).card = l := by rw [points,Finset.card_image_of_injective _ hy.2.1,Finset.card_fin]
    have hu := last_residue (P:=D.points (f y)) hy.2.2.2.1 (by rw [hz];exact hy.2.2.2.2.1) hy.2.2.2.2.2
    rw [hz] at hu
    exact hu.rescale p.scale_ne
  have he (y) (t) (hn : t ≠ 0) :
      Between (pull (g y) ((H.reparam f).coeff y)) (fun z => A (z,y)) (fun z => B (z,y)) t := by
    have hu := mul_ne_zero p.scale_ne hn
    have hd : HasDerivAt (fun z : ℂ => p.scale*z) p.scale t :=
      ((hasDerivAt_id t).const_mul p.scale).congr_deriv (mul_one _)
    have hv : HasDerivAt (g y) (p.scale * (-((p.scale*t)^2)⁻¹)) t := (hasDerivAt_inv hu).scomp t hd
    apply ((endEquation (A:=H.coeff (f y)) (d:=d) hu).scomp t hd).congr_deriv
    simp only [pull,hv.deriv,A,B,atInfinity,smul_sub,smul_mul_assoc,mul_smul_comm,smul_smul]
    rfl
  let K : Normal (H.reparam f) s g := ⟨B,A,D.lastMatrix ∘ f,
    ha.mono fun _ h => h.1,ha.mono fun _ h => h.2,by
      refine Eventually.of_forall fun t hn => ?_
      have hu := mul_ne_zero p.scale_ne hn
      exact ⟨scale_basis d hu,(scale_analytic d hu).comp_of_eq (analyticAt_const.fun_mul analyticAt_fst) rfl,he _ _ hn⟩⟩
  obtain ⟨L,m,hL,hl⟩ := D.flag.at_infinity d
  refine ⟨K,D.lastMatrix,D.regular_last,Eventually.of_forall fun _ => rfl,p.scale,p.scale_ne,L,hL,?_⟩
  filter_upwards [U.endMap p,(continuous_snd.tendsto ((0:ℂ),s)).eventually hb] with t ht hy hn
  have hu := mul_ne_zero p.scale_ne hn
  have hv := hl (f t.2) (p.scale*t.1) hu
  rw [←D.value] at hv
  change evaluate (L (f t.2)) (p.scale*t.1) = (p.scale*t.1)^m • (B t * F (f t.2,g t.2 t.1)) at hv
  dsimp only
  rw [hv,det_smul,det_mul]
  exact ⟨mul_ne_zero (pow_ne_zero _ (zpow_ne_zero _ hu)) (mul_ne_zero (scale_basis _ hu) (hy.2.2.1 _ (ht hn).2)),
    fun i => step_scalar (zpow_ne_zero _ hu) i⟩

end
end ZilberPink.Fuchsian.BoundaryFamily.SplitProfile
