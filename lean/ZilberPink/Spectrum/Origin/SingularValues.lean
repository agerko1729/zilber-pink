import ZilberPink.GramLeakSpectrum
import ZilberPink.RelativePositiveDrop
import ZilberPink.Spectrum.Origin.WeakLimit

/-!
# The empirical law of scaled logarithmic singular values

At a single cloud point the join with a shifted image of the
origin has a Gram determinant. Its normalized logarithm
approximates the threshold integral of the empirical law
uniformly in the threshold and the dimension. See §B3 of
OpenAI, *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Transport.Law
open MeasureTheory
noncomputable section
variable {I : Type*} [Fintype I] [Nonempty I] (x : I → ℝ)

/-- Repeated values keep their multiplicities. -/
def empirical : Law where
  μ := (Fintype.card I : ENNReal)⁻¹ • ∑ i, Measure.dirac (x i)
  prob := by
    constructor
    simp only [Measure.smul_apply,Measure.finsetSum_apply,measure_univ,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,mul_one,smul_eq_mul]
    exact ENNReal.inv_mul_cancel (by positivity) (by simp)
  sq_integrable := (integrable_finsetSum_measure.mpr fun _ _ =>
    integrable_dirac (by simp)).smul_measure (by simp)

theorem empirical_integral (f : ℝ → ℝ) :
    ∫ t, f t ∂(empirical x).μ = (∑ i, f (x i)) / Fintype.card I := by
  rw [empirical,integral_smul_measure,integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp [div_eq_mul_inv,mul_comm]

theorem empirical_test (rev : Bool) (t : ℝ) : (empirical x).test rev t =
    (∑ i, max ((if rev then -x i else x i) - t) 0) / Fintype.card I :=
  empirical_integral x _

theorem empirical_second : (empirical x).second = (∑ i, (x i)^2) / Fintype.card I :=
  empirical_integral x _

theorem empirical_mean : (empirical x).mean = (∑ i, x i) / Fintype.card I := empirical_integral x id

end
end ZilberPink.Transport.Law

namespace ZilberPink.Spectrum.Origin
open Matrix Unitary GramLeak Transport
open scoped ComplexOrder
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (g : Matrix I I ℂ) (τ t : ℝ)

theorem square_pos (hg : g.det ≠ 0) (i : I) : 0 < square g i := by
  have h := (posSemidef_self_mul_conjTranspose g).posDef_iff_det_ne_zero.mpr
    (by simp [det_mul,det_conjTranspose,hg])
  exact h.eigenvalues_pos i

def singularLog (i : I) := τ * Real.log (Real.sqrt (square g i))

def shiftGram : Matrix I I ℂ := 1 + (Real.exp (-2*t/τ) : ℂ) • (g*gᴴ)

theorem gram_det :
    (shiftGram g τ t).det = (↑(∏ i, (1 + Real.exp (-2*t/τ) * square g i)) : ℂ) := by
  let H := isHermitian_mul_conjTranspose_self g
  unfold shiftGram
  conv_lhs => rw [H.spectral_theorem,← map_smul,conjStarAlgAut_apply,det_one_add_mul_comm,
    ← mul_assoc,coe_star_mul_self,one_mul,← diagonal_smul,← diagonal_one,diagonal_add,det_diagonal]
  push_cast
  rfl

theorem gram_logdet : Real.log ‖(shiftGram g τ t).det‖ =
    ∑ i, Real.log (1 + Real.exp (-2*t/τ) * square g i) := by
  have hi i : 0 < 1 + Real.exp (-2*t/τ) * square g i :=
    add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg (Real.exp_pos _).le (square_nonneg _ _))
  rw [gram_det,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Finset.prod_pos fun i _ => hi i),
    Real.log_prod (fun i _ => (hi i).ne')]

private theorem log_one_add (x : ℝ) (hx : 0 < x) :
    max (Real.log x) 0 ≤ Real.log (1+x) ∧ Real.log (1+x) ≤ max (Real.log x) 0 + Real.log 2 := by
  refine ⟨max_le (Real.log_le_log hx (le_add_of_nonneg_left zero_le_one))
    (Real.log_nonneg (le_add_of_nonneg_right hx.le)),?_⟩
  rcases le_total x 1 with h|h
  · rw [max_eq_right (Real.log_nonpos hx.le h),zero_add]
    exact Real.log_le_log (by linarith) (by linarith)
  rw [max_eq_left (Real.log_nonneg h),← Real.log_mul hx.ne' (by norm_num)]
  exact Real.log_le_log (by linarith) (by linarith)

private theorem gram_term (hg : g.det ≠ 0) (ht : 0 < τ) (i : I) :
    let v := τ/2 * Real.log (1 + Real.exp (-2*t/τ) * square g i)
    let c := max (singularLog g τ i - t) 0
    c ≤ v ∧ v ≤ c + τ/2 * Real.log 2 := by
  let x := Real.exp (-2*t/τ) * square g i
  have hp := square_pos g hg i
  have he : τ/2 * Real.log x = singularLog g τ i - t := by
    unfold x singularLog
    rw [Real.log_sqrt hp.le,Real.log_mul (Real.exp_ne_zero _) hp.ne',Real.log_exp]
    field_simp
    ring
  obtain ⟨hl,hu⟩ := log_one_add x (mul_pos (Real.exp_pos _) hp)
  have hn : 0 ≤ τ/2 := by positivity
  have h₁ := mul_le_mul_of_nonneg_left hl hn
  have h₂ := mul_le_mul_of_nonneg_left hu hn
  rw [mul_add] at h₂
  rw [mul_max_of_nonneg _ _ hn,he,mul_zero] at h₁ h₂
  exact ⟨h₁,h₂⟩

variable [Nonempty I]

def singularLaw := Law.empirical (singularLog g τ)

theorem singularLaw_test (rev : Bool) :
    (singularLaw g τ).test rev t =
      (∑ i, max ((if rev then -singularLog g τ i else singularLog g τ i) - t) 0) / Fintype.card I :=
  Law.empirical_test _ _ _

theorem singularLaw_second : (singularLaw g τ).second =
    (∑ i, (singularLog g τ i)^2) / Fintype.card I := Law.empirical_second _

theorem singularLaw_mean (hg : g.det ≠ 0) :
    (singularLaw g τ).mean = τ / Fintype.card I * Real.log ‖g.det‖ := by
  have he : (g*gᴴ).det = ∏ i, (square g i : ℂ) :=
    (isHermitian_mul_conjTranspose_self g).det_eq_prod_eigenvalues
  have hh := congrArg norm he
  simp only [det_mul,det_conjTranspose,norm_mul,norm_star,norm_prod,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (square_nonneg g _)] at hh
  rw [singularLaw,Law.empirical_mean]
  simp only [singularLog,Real.log_sqrt (square_nonneg g _),← Finset.mul_sum,← Finset.sum_div]
  rw [← Real.log_prod (fun i _ => (square_pos g hg i).ne'),← hh,← pow_two,Real.log_pow]
  ring

theorem gram_call (hg : g.det ≠ 0) (ht : 0 < τ) :
    let v := τ/(2*Fintype.card I) * Real.log ‖(shiftGram g τ t).det‖
    0 ≤ v - (singularLaw g τ).test false t ∧
      v - (singularLaw g τ).test false t ≤ τ/2 * Real.log 2 := by
  have hn : 0 < (Fintype.card I : ℝ) := by positivity
  have hl := Finset.sum_le_sum (s:=Finset.univ) fun i _ => (gram_term g τ t hg ht i).1
  have hu := Finset.sum_le_sum (s:=Finset.univ) fun i _ => (gram_term g τ t hg ht i).2
  simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at hl hu
  have hd (a b : ℝ) : τ/(2*Fintype.card I)*a - b/Fintype.card I = (τ/2*a-b)/Fintype.card I := by ring
  simp only [gram_logdet,singularLaw_test,Bool.false_eq_true,↓reduceIte,hd]
  exact ⟨div_nonneg (sub_nonneg.mpr hl) hn.le,(div_le_iff₀ hn).mpr (by linarith only [hu])⟩

end
end ZilberPink.Spectrum.Origin

/-!
## A perturbation of negligible rank fixes the origin

At most twice the rank of the perturbation contributes to the
singular logarithms. An eventual second moment bound therefore
makes the first moment vanish. This fixes the origin even when
second moments of the empirical laws do not converge. See §B3
of OpenAI, *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Origin
open Matrix Unitary GramLeak Transport Filter MeasureTheory
open scoped ComplexOrder Topology
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] (g : Matrix I I ℂ)

omit [DecidableEq I] in
private theorem rank_sum (a b : Matrix I I ℂ) : (a+b).rank ≤ a.rank + b.rank := by
  have h : (a+b).mulVecLin.range ≤ a.mulVecLin.range ⊔ b.mulVecLin.range := by
    rintro _ ⟨v,rfl⟩
    change (a+b).mulVec v ∈ _
    rw [Matrix.add_mulVec]
    exact Submodule.add_mem_sup ⟨v,rfl⟩ ⟨v,rfl⟩
  exact (Submodule.finrank_mono h).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)

theorem square_ne_one_card :
    (Finset.univ.filter (fun i => square g i ≠ 1)).card ≤ 2 * (g-1).rank := by
  classical
  let H := isHermitian_mul_conjTranspose_self g
  let d := fun i => (square g i : ℂ) - 1
  have he : diagonal d = conjStarAlgAut ℂ _ (star H.eigenvectorUnitary) (g*gᴴ-1) := by
    rw [map_sub,map_one,H.conjStarAlgAut_star_eigenvectorUnitary,← diagonal_one,diagonal_sub]
    rfl
  have hc : (diagonal d).rank = (Finset.univ.filter (fun i => square g i ≠ 1)).card := by
    rw [rank_diagonal,Fintype.card_subtype]
    simp [d,sub_eq_zero]
  have hg : g*gᴴ-1 = (g-1)*gᴴ + (g-1)ᴴ := by
    rw [sub_mul,one_mul,conjTranspose_sub,conjTranspose_one]
    abel
  rw [← hc,he,conjStarAlgAut_apply]
  refine ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)).trans ?_
  rw [hg,two_mul]
  exact (rank_sum _ _).trans (add_le_add (rank_mul_le_left _ _) (rank_conjTranspose _).le)

variable [Nonempty I]

private theorem firstAbove_abs (P : Law) : P.firstAbove 0 = ∫ x, |x| ∂P.μ := by
  simpa [Law.firstAbove,Law.residual] using (P.residual_integral_eq (le_refl 0)).symm

theorem singularLaw_first_sq (τ : ℝ) :
    ((singularLaw g τ).firstAbove 0)^2 ≤
      2 * ((g-1).rank / (Fintype.card I : ℝ)) * (singularLaw g τ).second := by
  classical
  let S := Finset.univ.filter (fun i => square g i ≠ 1)
  let x := singularLog g τ
  have h₁ : ∑ i ∈ S, |x i| = ∑ i, |x i| := by
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    have he : square g i = 1 := by simpa [S] using hi
    simp [x,singularLog,he]
  have h₂ : ∑ i ∈ S, (x i)^2 ≤ ∑ i, (x i)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _
  have hc : (S.card : ℝ) ≤ 2 * (g-1).rank := by exact_mod_cast square_ne_one_card g
  have h := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun i => |x i|)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one,sq_abs,h₁] at h
  have hb := h.trans (mul_le_mul hc h₂ (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  rw [singularLaw_second,firstAbove_abs,singularLaw,Law.empirical_integral,div_pow]
  refine (div_le_div_of_nonneg_right hb (sq_nonneg (Fintype.card I : ℝ))).trans_eq ?_
  simp only [x,div_eq_mul_inv,← inv_pow]
  ring

section Limits
variable {α : Type*} {l : Filter α} {V : α → Type}
    [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)] [∀ i, Nonempty (V i)]
    (G : ∀ i, Matrix (V i) (V i) ℂ) (τ : α → ℝ) {C : ℝ}
    (h : ∀ᶠ i in l, (singularLaw (G i) (τ i)).second ≤ C)
    (hr : Tendsto (fun i => (G i-1).rank / (Fintype.card (V i) : ℝ)) l (𝓝 0))

include h hr in
theorem sparse_first : Tendsto (fun i => (singularLaw (G i) (τ i)).firstAbove 0) l (𝓝 0) := by
  have hu := (((hr.const_mul 2).mul_const C).sqrt)
  simp only [mul_zero,zero_mul,Real.sqrt_zero] at hu
  refine squeeze_zero' (Eventually.of_forall fun i => (singularLaw (G i) (τ i)).firstAbove_nonneg le_rfl)
    (h.mono fun i hi => ?_) hu
  exact Real.le_sqrt_of_sq_le ((singularLaw_first_sq (G i) (τ i)).trans
    (mul_le_mul_of_nonneg_left hi (by positivity)))

include h hr in
/-- Apply to the completed relative law obtained in `Shifted.limit_component`. -/
theorem sparse_point [l.NeBot] {X : Type*} [MetricSpace X] (R : RelativeLaws X) {u v : X}
    (ht : ∀ b s, Tendsto (fun i => (singularLaw (G i) (τ i)).test b s) l
      (𝓝 ((R.law u v).test b s))) : v = u := by
  let Q := R.law u v
  have he : Q.firstAbove 0 = 0 :=
    tendsto_nhds_unique ((ht false 0).add (ht true 0)) (sparse_first G τ h hr)
  rw [firstAbove_abs] at he
  have ha := (integral_eq_zero_iff_of_nonneg (fun x => abs_nonneg x) Q.identity_integrable.abs).mp he
  have hz : Q.second = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [ha] with x hx
    simp [abs_eq_zero.mp hx]
  exact (dist_eq_zero.mp (sq_eq_zero_iff.mp ((R.second u v).symm.trans hz))).symm

end Limits
end
end ZilberPink.Spectrum.Origin
