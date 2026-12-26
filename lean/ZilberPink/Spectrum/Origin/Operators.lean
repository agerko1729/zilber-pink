import ZilberPink.ArithmeticJets.Transport
import ZilberPink.CauchyGateLimits
import ZilberPink.Spectrum.Origin.SingularValues
import ZilberPink.Spectrum.Volumes.Packets

/-!
# Operator bounds at the representative of a sampled place

The representative selected in a packet and the embedding used
by the panel may differ by complex conjugation. Euclidean
operator norms in both directions agree. No invariance of the
local tensor price under complex conjugation is assumed.
-/

namespace ZilberPink.Spectrum.Adelic
open NumberField Matrix CauchyJet CauchyGate
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]

private theorem norm_vector (e : ℂ ≃+* ℂ) (h : ∀ x, ‖e x‖ = ‖x‖) (v : I → ℂ) :
    ‖eu (e ∘ v)‖ = ‖eu v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => congrArg (·^2) (h (v i))

variable [DecidableEq J]

private theorem norm_map_le (e : ℂ ≃+* ℂ) (h : ∀ x, ‖e x‖ = ‖x‖) (M : Matrix I J ℂ) :
    ‖M.map e‖ ≤ ‖M‖ := by
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
  let u := e.symm ∘ v.ofLp
  have hv : v.ofLp = e ∘ u := funext fun i => (e.apply_symm_apply _).symm
  have hm : (M.map e).mulVec (e ∘ u) = e ∘ M.mulVec u := by
    ext i
    simp only [mulVec,dotProduct,Function.comp_apply,Matrix.map_apply,map_sum,map_mul]
  change ‖eu ((M.map e).mulVec v.ofLp)‖ ≤ ‖M‖ * ‖eu v.ofLp‖
  rw [hv,hm,norm_vector e h,norm_vector e h]
  exact M.l2_opNorm_mulVec (eu u)

variable {K : Type*} [Field K] (j : K →+* ℂ) (w : InfinitePlace K) (hw : InfinitePlace.mk j = w)

include hw in
theorem norm_embedding (M : Matrix I J K) : ‖M.map w.embedding‖ = ‖M.map j‖ := by
  let e := orientation j w
  have hn x : ‖e x‖ = ‖x‖ := by
    simpa only [map_zero,dist_zero_right] using (orientation_isometry j w).dist_eq x 0
  have hs x : ‖e.symm x‖ = ‖x‖ := by rw [← hn (e.symm x),e.apply_symm_apply]
  have he : M.map w.embedding = (M.map j).map e := by
    ext a b
    exact (orientation_apply j w hw (M a b)).symm
  have hi : M.map j = (M.map w.embedding).map e.symm := by rw [he]; ext; simp
  exact le_antisymm (he ▸ norm_map_le e hn (M.map j)) (hi ▸ norm_map_le e.symm hs (M.map w.embedding))

private theorem embedded_inv (M : Matrix J J K) : (M.map j)⁻¹ = M⁻¹.map j := by
  change (j.mapMatrix M)⁻¹ = j.mapMatrix M⁻¹
  by_cases h : IsUnit M.det
  · apply inv_eq_right_inv
    rw [← map_mul,mul_nonsing_inv M h,map_one]
  have he : ¬ IsUnit (j.mapMatrix M).det := by
    rw [← RingHom.map_det]
    simpa [isUnit_iff_ne_zero] using h
  rw [nonsing_inv_apply_not_isUnit _ h,nonsing_inv_apply_not_isUnit _ he,map_zero]

include hw in
theorem norm_embedding_inv (M : Matrix J J K) : ‖(M.map w.embedding)⁻¹‖ = ‖(M.map j)⁻¹‖ := by
  rw [embedded_inv,embedded_inv,norm_embedding j w hw]

include hw in
/-- Pass the two short-path estimates to the embedding in `Layout.reading`. -/
theorem approx_logs (M : Matrix J J K) (hm : M.det ≠ 0) {A B : Matrix J J ℂ} {t c : ℝ}
    (h : Approx t c A (M.map j)) (k : Approx t c B (M⁻¹.map j)) :
    |Real.log ‖M.map w.embedding‖| ≤ (c-1)*t ∧ |Real.log ‖(M.map w.embedding)⁻¹‖| ≤ (c-1)*t := by
  rw [norm_embedding j w hw,norm_embedding_inv j w hw,embedded_inv]
  apply h.logs k
  change j.mapMatrix M * j.mapMatrix M⁻¹ = 1
  rw [← map_mul,mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hm),map_one]

end
end ZilberPink.Spectrum.Adelic

/-!
## Singular logarithms of arithmetic circuits

Use both operator norms to bound every atom of the law at the origin.
At a short-path reading the bound is independent of the size of the
register. See Appendix A.2 of the manuscript and §B3 of OpenAI,
*Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Origin
open Matrix GramLeak NumberField CauchyGate Filter
open scoped Matrix.Norms.L2Operator ComplexOrder Topology
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {g z : Matrix I I ℂ}

theorem square_lower (h : g*z = 1) (i : I) : 1 ≤ ‖z‖^2 * square g i := by
  let H := isHermitian_mul_conjTranspose_self g
  let x := H.eigenvectorBasis i
  have he : (zᴴ*z)*(g*gᴴ) = 1 := by
    rw [mul_assoc,← mul_assoc z,mul_eq_one_comm.mp h,one_mul,← conjTranspose_mul,h,conjTranspose_one]
  have hb := (zᴴ*z).l2_opNorm_mulVec ((EuclideanSpace.equiv I ℂ).symm ((g*gᴴ) *ᵥ x))
  change ‖(EuclideanSpace.equiv I ℂ).symm ((zᴴ*z) *ᵥ ((g*gᴴ) *ᵥ x))‖ ≤ _ at hb
  rw [mulVec_mulVec,he,one_mulVec,H.mulVec_eigenvectorBasis] at hb
  change ‖x‖ ≤ ‖zᴴ*z‖ * ‖square g i • x‖ at hb
  simpa only [l2_opNorm_conjTranspose_mul_self,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (square_nonneg g i),show ‖x‖ = 1 from H.eigenvectorBasis.orthonormal.1 i,
    mul_one,pow_two] using hb

theorem singularLog_bounds (h : g*z = 1) (i : I) :
    -Real.log ‖z‖ ≤ Real.log (Real.sqrt (square g i)) ∧
      Real.log (Real.sqrt (square g i)) ≤ Real.log ‖g‖ := by
  have hl := square_lower h i
  have hp := zero_lt_one.trans_le hl
  have hg := pos_of_mul_pos_right hp (sq_nonneg _)
  have hz := pos_of_mul_pos_left hp hg.le
  have ha := Real.log_nonneg hl
  have hb := Real.log_le_log hg (square_le g i)
  rw [Real.log_sqrt hg.le]
  rw [Real.log_mul hz.ne' hg.ne',Real.log_pow] at ha
  rw [Real.log_pow] at hb
  simp only [Nat.cast_ofNat] at ha hb
  constructor <;> linarith only [ha,hb]

theorem singularLog_le (τ : ℝ) (h : g*z = 1) {F : ℝ}
    (hg : |Real.log ‖g‖| ≤ F) (hz : |Real.log ‖z‖| ≤ F) (i : I) :
    |singularLog g τ i| ≤ |τ| * F := by
  rw [singularLog,abs_mul]
  obtain ⟨ha,hb⟩ := singularLog_bounds h i
  exact mul_le_mul_of_nonneg_left (abs_le.mpr
    ⟨(neg_le_neg ((le_abs_self _).trans hz)).trans ha,hb.trans ((le_abs_self _).trans hg)⟩)
    (abs_nonneg _)

theorem singularLaw_bound [Nonempty I] (τ : ℝ) (h : g*z = 1) {F : ℝ}
    (hg : |Real.log ‖g‖| ≤ F) (hz : |Real.log ‖z‖| ≤ F) :
    (singularLaw g τ).second ≤ (τ * F)^2 := by
  rw [singularLaw_second,div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  have hi (i : I) := pow_le_pow_left₀ (abs_nonneg _) (singularLog_le τ h hg hz i) 2
  simpa [mul_pow,sq_abs,mul_comm] using Finset.sum_le_sum (s:=Finset.univ) fun i _ => hi i

section
variable {K : Type*} [Field K] {V : Matrix I I K}

private theorem mapped_inverse (hv : V.det ≠ 0) (σ : K →+* ℂ) :
    V.map σ * (V⁻¹).map σ = 1 := by
  rw [← Matrix.map_mul,V.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hv)]
  exact map_one σ.mapMatrix

/-- At a legal short-path reading, use the errors in both directions
before passing to the sampled representative of the place. -/
theorem approx_second [Nonempty I] (τ : ℝ) (hv : V.det ≠ 0)
    {j : K →+* ℂ} {w : InfinitePlace K} (h : InfinitePlace.mk j = w)
    {P Q : Matrix I I ℂ} {t M : ℝ}
    (hf : Approx t M P (V.map j)) (hr : Approx t M Q ((V⁻¹).map j)) :
    (singularLaw (V.map w.embedding) τ).second ≤ (τ * ((M-1)*t))^2 := by
  have he := Adelic.approx_logs j w h V hv hf hr
  have hi := mapped_inverse hv w.embedding
  rw [inv_eq_right_inv hi] at he
  exact singularLaw_bound τ hi he.1 he.2

end

/-- The unconditional slope at each infinite place does not involve
the dimension of the arithmetic register. -/
theorem place_second [Nonempty I] {L : FrameTaylor.FieldOfConstants} [NumberField L]
    {S : Finset L} {B : FinitePlace L → ℝ} {E C H : ℝ} {Q k d l : ℕ}
    {V : Matrix I I L} (h : PlaceBounds S B E C H Q k d l V) (hv : V.det ≠ 0)
    (τ : ℝ) (w : InfinitePlace L) :
    (singularLaw (V.map w.embedding) τ).second ≤
      (τ * (Real.log 8 + 3*k*(E + (4*d + 2*l)*Real.log (8*scale S w))))^2 := by
  have he := h.1 w.embedding
  rw [w.mk_embedding] at he
  exact singularLaw_bound τ (mapped_inverse hv w.embedding) he.1 he.2

/-- A uniform approximation constant and a vanishing temperature
suffice. The sampled places, modes and register sizes may all vary. -/
theorem approx_second_zero {K α : Type*} [Field K] {J : α → Type}
    [∀ a, Fintype (J a)] [∀ a, Nonempty (J a)] [∀ a, DecidableEq (J a)]
    (V : ∀ a, Matrix (J a) (J a) K) (w : α → InfinitePlace K)
    {τ : α → ℝ} {l : Filter α} (ht : Tendsto τ l (𝓝 0)) {M : ℝ}
    (ha : ∀ᶠ a in l, (V a).det ≠ 0 ∧ ∃ j : K →+* ℂ, InfinitePlace.mk j = w a ∧
      ∃ (t : ℝ) (P Q : Matrix (J a) (J a) ℂ),
        Approx t M P ((V a).map j) ∧ Approx t M Q (((V a)⁻¹).map j)) :
    Tendsto (fun a => (singularLaw ((V a).map (w a).embedding) (τ a)).second) l (𝓝 0) := by
  have hb : Tendsto (fun a => (τ a * (M-1))^2) l (𝓝 0) := by
    simpa using (ht.mul_const (M-1)).pow 2
  refine squeeze_zero' (Eventually.of_forall ?_) ?_ hb
  · intro a
    rw [singularLaw_second]
    positivity
  filter_upwards [ha] with a h
  obtain ⟨hv,j,hj,t,P,Q,hf,hr⟩ := h
  refine (approx_second (τ a) hv hj hf hr).trans ?_
  rw [← mul_assoc,mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ hf.nonneg hf.le_one)

end
end ZilberPink.Spectrum.Origin
