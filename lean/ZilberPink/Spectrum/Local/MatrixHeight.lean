import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import ZilberPink.Spectrum.Local.Product
import ZilberPink.Spectrum.Local.Minor
import ZilberPink.Spectrum.Local.Determinant
import ZilberPink.Spectrum.Local.Places

/-!
# Determinant bounds at an exponential rank gap

The determinant is that of a full rank minor of each power,
chosen over the global field. It need not be a power of one
specified minor. After dividing by the power length and the size
of the minor, the contribution from the low-rank term decays
exponentially. The archimedean Frobenius factor survives the limit.

This proves the two-leg case of the height estimate in OpenAI,
*Adelic comparison for tensors and Hodge filtrations*, §A3, with an
additional rank term. The proof uses determinants and the product
formula.
-/

namespace ZilberPink.Spectrum.Local
open Filter
noncomputable section

def inflation (a c : ℝ) := max 1 (c/Real.exp a)

theorem one_le_inflation (a c : ℝ) : 1 ≤ inflation a c := le_max_left _ _

def detBound (k a c δ : ℝ) (n : ℕ) :=
  a - k + Real.log 6 / n + Real.exp (-δ)^n * Real.log (inflation a c)

theorem detBound_limit (k a c δ : ℝ) (hd : 0 < δ) :
    Tendsto (detBound k a c δ) atTop (nhds (a-k)) := by
  have h' := tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos (-δ)).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hd))
  have h := (tendsto_const_nhds (x := a-k)).add
    (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop :
      Tendsto (fun n : ℕ => Real.log 6 / n) atTop (nhds 0))
  simpa only [add_zero, zero_mul] using (h.add (h'.mul_const (Real.log (inflation a c))))

theorem det_excess {r a k c e z x δ : ℝ} (hr : 0 < r) (hc : 0 ≤ c)
    (he : 0 ≤ e) (hz : 0 ≤ z) (hx : 0 < x) {n D t : ℕ}
    (hn : 0 < n) (hD : (D : ℝ) = r^n) (ht : (t : ℝ) ≤ Real.exp (Real.log r - δ)^n)
    (her : e ≤ Real.exp a ^ n) (hzr : z ≤ c^n + e)
    (hb : ∀ η : ℝ, 1 ≤ η → x ≤ η^t * (2 * (z/η + e) / Real.exp k ^ n)^D) :
    Real.log x ≤ (D:ℝ)*n*detBound k a c δ n := by
  let B := inflation a c
  have hB : 1 ≤ B := one_le_inflation a c
  have hBp := zero_lt_one.trans_le hB
  have hu := hb (B^n) (one_le_pow₀ hB)
  have hl : z / B^n ≤ 2 * Real.exp a^n := by
    apply (div_le_iff₀ (pow_pos hBp _)).mpr
    have h₁ : c ≤ B * Real.exp a := (div_le_iff₀ (Real.exp_pos _)).mp (le_max_right _ _)
    have h₂ := pow_le_pow_left₀ hc h₁ n
    have h₃ : Real.exp a^n ≤ B^n * Real.exp a^n :=
      le_mul_of_one_le_left (pow_pos (Real.exp_pos _) _).le (one_le_pow₀ hB)
    rw [mul_pow] at h₂
    linarith only [her, hzr, h₂, h₃]
  have hs : x ≤ (B^n)^t * (6 * Real.exp (a-k)^n)^D := by
    refine hu.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ D)
      (pow_pos (pow_pos hBp _) _).le)
    rw [Real.exp_sub, div_pow, ← mul_div_assoc, div_le_div_iff_of_pos_right (pow_pos (Real.exp_pos _) _)]
    linarith only [hl, her]
  have ht' : (t:ℝ) ≤ D * Real.exp (-δ)^n := by
    simpa only [hD, sub_eq_add_neg, Real.exp_add, Real.exp_log hr, mul_pow] using ht
  have hlog := Real.log_le_log hx hs
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_exp] at hlog
  have hmul := mul_le_mul_of_nonneg_right ht'
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Real.log_nonneg hB))
  have heq : (D:ℝ)*n*detBound k a c δ n =
      D * Real.exp (-δ)^n * (n * Real.log B) + D * (Real.log 6 + n*(a-k)) := by
    unfold detBound B
    field_simp
    ring
  rw [heq]
  exact hlog.trans (add_le_add_left hmul _)

end
end ZilberPink.Spectrum.Local

/-!
## An adelic height bound on two legs

Use the same full-rank minor at all places. A decomposition
into a small tensor and a tensor of exponentially smaller
spectral value bounds the determinant of this minor.
-/

namespace ZilberPink.Spectrum.Local
open Tensor Filter
noncomputable section
variable {K : Type*} [Field K]

private theorem norm_neg (F : LocalNorm Bool K) (A : Raw Bool K) :
    F.norm {A with val := -A.val} = F.norm A := by
  have h : -A.val = fun x => (-1 : K) * A.val x := funext fun _ => (neg_one_mul _).symm
  rw [h, F.scale]
  simp

def MinorBound (F : LocalNorm Bool K) (θ : ℝ) : Prop :=
  ∀ (A : Raw Bool K) (Z E : A.Index → K) (d : ℕ), 0 < d →
  ∀ (x : Fin d ↪ A.site false) (y : Fin d ↪ A.site true) (η : ℝ), 1 ≤ η →
    let B := {A with val := Z}
    let C := {A with val := E}
    let M := B.toMatrix.submatrix x y
    let N := C.toMatrix.submatrix x y
    F.a ((M+N).det) ≤ η^M.rank * (2*(F.norm B/η + F.norm C)/(d:ℝ)^θ)^d

variable (f : Tensor Bool K →+* ℝ) (hf : MonotoneMap (· ≤ ·) f)
include hf

theorem log_minor (A : Regular Bool K) (F : LocalNorm Bool K) {θ : ℝ} (hb : MinorBound F θ)
    {n d : ℕ} (hn : 0 < n) (hd : (d:ℝ) = f (ofRaw A.val)^n)
    (x : Fin d ↪ (A.val.power n).site false) (y : Fin d ↪ (A.val.power n).site true)
    (hu : ((A.val.power n).toMatrix.submatrix x y).det ≠ 0)
    (E Z : (A.val.power n).Index → K) (h : (A.val.power n).val = E+Z) {δ a : ℝ}
    (hl : f (ofRaw {A.val.power n with val := Z}) ≤ Real.exp (Real.log (f (ofRaw A.val))-δ)^n)
    (he : F.norm {A.val.power n with val := E} ≤ Real.exp a^n) :
    Real.log (F.a ((A.val.power n).toMatrix.submatrix x y).det) ≤
      (d:ℝ)*n*detBound (θ*Real.log (f (ofRaw A.val))) a (F.norm A.val) δ n := by
  let T := A.val.power n
  let B := {T with val := Z}
  let C := {T with val := E}
  let M := B.toMatrix.submatrix x y
  let N := C.toMatrix.submatrix x y
  have hr := eval_pos f hf A
  have hd' : 0 < d := Nat.cast_pos.mp (hd.symm ▸ pow_pos hr n)
  have hT : T.toMatrix.submatrix x y = M+N := by
    ext i j
    exact congrFun (h.trans (add_comm _ _)) _
  have ht : (M.rank:ℝ) ≤ Real.exp (Real.log (f (ofRaw A.val))-δ)^n := by
    refine (Nat.cast_le.mpr (B.toMatrix.rank_submatrix_le x y)).trans ?_
    rw [← B.matrix_eval f]
    exact hl
  have hZ : F.norm B ≤ F.norm A.val^n + F.norm C := by
    have heq : T.val + (-E) = Z := by rw [show T.val = E + Z from h]; abel
    have h' := F.add T T.val (-E)
    rw [heq] at h'
    change F.norm B ≤ F.norm T + F.norm {C with val := -C.val} at h'
    rwa [norm_neg, F.power] at h'
  have hp : (d:ℝ)^θ = Real.exp (θ*Real.log (f (ofRaw A.val)))^n := by
    rw [hd, Real.rpow_def_of_pos (pow_pos hr n), Real.log_pow, ← Real.exp_nat_mul]
    congr 1
    ring
  refine det_excess hr (F.nonneg _) (F.nonneg C) (F.nonneg B) (F.a.pos hu)
    hn hd ht he hZ fun η hη => ?_
  rw [← hp, hT]
  exact hb T Z E d hd' x y η hη

/-- Product formula only for minors with entries drawn from the
powers of this array suffices. -/
theorem exclusion_of_minors {V : Type*} (F : V → LocalNorm Bool K) (w θ : V → ℝ)
    (A : Regular Bool K) (s : Finset V) (hw : ∀ v ∈ s, 0 ≤ w v)
    (hm : ∀ v ∈ s, MinorBound (F v) (θ v))
    (hp : ∀ (n d : ℕ) (x : Fin d ↪ (A.val.power n).site false)
      (y : Fin d ↪ (A.val.power n).site true), ((A.val.power n).toMatrix.submatrix x y).det ≠ 0 →
      0 ≤ ∑ v ∈ s, w v * Real.log ((F v).a ((A.val.power n).toMatrix.submatrix x y).det)) :
    HeightExclusion f F w A s ((∑ v ∈ s, w v * θ v) * Real.log (f (ofRaw A.val))) := by
  intro δ hδ a ha
  let r := f (ofRaw A.val)
  let b (n : ℕ) (v : V) := detBound (θ v * Real.log r) (a v) ((F v).norm A.val) δ n
  have hn : (∑ v ∈ s, w v * (a v - θ v * Real.log r)) < 0 := by
    simp only [mul_sub, ← mul_assoc, Finset.sum_sub_distrib, ← Finset.sum_mul, sub_neg]
    exact ha
  have hl : Tendsto (fun n => ∑ v ∈ s, w v * b n v) atTop
      (nhds (∑ v ∈ s, w v * (a v - θ v * Real.log r))) :=
    tendsto_finsetSum s fun v _ => (detBound_limit _ _ _ _ hδ).const_mul (w v)
  filter_upwards [eventually_gt_atTop (0:ℕ), hl.eventually (gt_mem_nhds hn)] with n hpos hneg
  intro h
  let T := A.val.power n
  let d := T.toMatrix.rank
  have hd : (d:ℝ) = r^n := by
    rw [show (d:ℝ) = f (ofRaw T) from (T.matrix_eval f).symm, Tensor.power, map_pow]
  obtain ⟨x, y, hxy⟩ := T.matrix_minor
  have hM : 0 ≤ (d:ℝ)*n*(∑ v ∈ s, w v * b n v) := by
    rw [Finset.mul_sum]
    apply (hp n d x y hxy).trans
    refine Finset.sum_le_sum fun v hv => ?_
    obtain ⟨E,Z,heq,hz,he⟩ := h v hv
    have he' := log_minor f hf A (F v) (hm v hv) hpos hd x y hxy E Z heq hz he
    rw [mul_left_comm ((d:ℝ)*n) (w v)]
    exact mul_le_mul_of_nonneg_left he' (hw v hv)
  have hp' : (0:ℝ) < d := hd.symm ▸ pow_pos (eval_pos f hf A) n
  exact (mul_neg_of_pos_of_neg (mul_pos hp' (Nat.cast_pos.mpr hpos)) hneg).not_ge hM

end
end ZilberPink.Spectrum.Local

/-!
## Two-leg adelic product inequality

The lower bound contains half the logarithm of the matrix
rank, in addition to the geometric price. The place weights
are normalized by the degree of the number field.
-/

namespace ZilberPink.Spectrum.Local
open NumberField Tensor
noncomputable section
variable {K : Type*} [Field K]

private theorem minor_arch (σ : K →+* ℂ) : MinorBound (LocalNorm.archimedean σ) (1/2) := by
  intro A Z E d hd x y η hη
  dsimp only
  let F : LocalNorm Bool K := LocalNorm.archimedean σ
  let B := {A with val := Z}
  let C := {A with val := E}
  haveI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have hs (u : A.Index → K) :=
    LocalNorm.submatrix_sq_le σ {A with val := u} x y x.injective y.injective
  have h := det_perturb_frobenius (B.toMatrix.submatrix x y) (C.toMatrix.submatrix x y)
    σ hη (F.nonneg _) (F.nonneg _) (hs Z) (hs E)
  rw [Fintype.card_fin, Real.sqrt_eq_rpow] at h
  exact h

private theorem minor_ultra (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v) :
    MinorBound (LocalNorm.maximum v) 0 := by
  intro A Z E d _ x y η hη
  dsimp only
  let F : LocalNorm Bool K := LocalNorm.maximum v
  let B := {A with val := Z}
  let C := {A with val := E}
  have h := det_perturb_ultra v hv (B.toMatrix.submatrix x y) (C.toMatrix.submatrix x y)
    hη (F.nonneg _) (F.nonneg _) (F.submatrix_le B x y) (F.submatrix_le C x y)
  rw [Fintype.card_fin] at h
  rw [Real.rpow_zero, div_one]
  have h₁ := div_nonneg (F.nonneg B) (zero_le_one.trans hη)
  have h₂ := F.nonneg C
  refine h.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (h₂.trans (le_max_right _ _)) ?_ d) (pow_nonneg (zero_le_one.trans hη) _))
  exact max_le (by linarith only [h₁, h₂]) (by linarith only [h₁, h₂])

variable [NumberField K] [Scaling K]

private def gain : Places K → ℝ
  | .inl _ => 1/2
  | .inr _ => 0

private theorem minor_place (v : Places K) : MinorBound (Scaled.placesNorm v) (gain v) := by
  rcases v with v|v
  · exact minor_arch v.embedding
  exact minor_ultra (Scaled.finiteAbs v) (Scaled.ultra v)

private theorem sum_gain (s : Finset (Places K)) (hs : atInfinity K ⊆ s) :
    ∑ v ∈ s, Scaled.weight v * gain v = 1/2 := by
  classical
  have hsum : ∑ v ∈ atInfinity K, Scaled.weight v * gain v = ∑ v ∈ s, Scaled.weight v * gain v :=
    Finset.sum_subset hs fun v _ hv => by
      cases v with
      | inl v => exact (hv (inl_mem_atInfinity v)).elim
      | inr v => exact mul_zero _
  rw [← hsum, show (∑ v ∈ atInfinity K, Scaled.weight v * gain v) =
      ∑ v ∈ atInfinity K, Scaled.weight v * (1/2) from Finset.sum_congr rfl (fun v hv => by
        cases v with
        | inl v => rfl
        | inr v => exact (inr_not_mem_atInfinity v hv).elim),
    ← Finset.sum_mul, Scaled.sum_weight_atInfinity, one_mul]

theorem matrix_height (f : Tensor Bool K →+* ℝ) (hf : MonotoneMap (· ≤ ·) f)
    (A : Regular Bool K) (s : Finset (Places K)) (hs : atInfinity K ⊆ s)
    (hi : ∀ v ∉ s, (Scaled.placesNorm v).norm A.val ≤ 1) :
    HeightExclusion f Scaled.placesNorm Scaled.weight A s ((1/2) * Real.log (A.val.toMatrix.rank : ℝ)) := by
  rw [← A.val.matrix_eval f, ← sum_gain s hs]
  apply exclusion_of_minors f hf Scaled.placesNorm Scaled.weight gain A s
    (fun v _ => (Scaled.weight_pos v).le) (fun v _ => minor_place v)
  intro n d x y hd
  simp only [Scaled.placesNorm_a]
  apply Scaled.log_product_nonneg s hd
  rintro (v | v) hv
  · exact (hv (hs (inl_mem_atInfinity v))).elim
  let F : LocalNorm Bool K := Scaled.placesNorm (.inr v)
  have hF : F.norm (A.val.power n) ≤ 1 := by
    rw [F.power]
    exact pow_le_one₀ (F.nonneg _) (hi _ hv)
  exact det_integral (Scaled.finiteAbs v) (Scaled.ultra v) _ fun i j =>
    (F.submatrix_le _ x y i j).trans hF

open MeasureTheory

def matrixPoint (K : Type*) [Field K] [NumberField K] : Tensor Bool K →+* ℝ :=
  exists_modular.choose

omit [Scaling K] in
theorem matrix_mono : MonotoneMap (· ≤ ·) (matrixPoint K) :=
  fun _ _ h => exists_modular.choose_spec _ _ (blocked_of_le h)

abbrev MatrixSamples (K : Type*) [Field K] [NumberField K] [Scaling K] (q : ℝ) :=
  Samples (costsAt (matrixPoint K) Scaled.placesNorm q)

theorem matrix_distribution (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    letI := borel (MatrixSamples K q)
    ∃ μ : ProbabilityMeasure (MatrixSamples K q), ∀ (A : Regular Bool K)
      (s : Finset (Places K)), atInfinity K ⊆ s → (∀ v ∉ s, (Scaled.placesNorm v).norm A.val ≤ 1) →
      (q/2) * Real.log (A.val.toMatrix.rank : ℝ) ≤ ∫ ψ, ∑ v ∈ s,
        Scaled.weight v * (Real.log ((ψ v).value A) - (1-q) * Real.log (A.val.toMatrix.rank : ℝ))
        ∂(μ : Measure (MatrixSamples K q)) := by
  borelize (MatrixSamples K q)
  let b (A : Regular Bool K) := (1/2:ℝ) * Real.log (A.val.toMatrix.rank : ℝ)
  have hb (A B : Regular Bool K) : b (A.times B) = b A + b B := by
    have h := geometric_add (matrixPoint K) matrix_mono (1/2) A B
    simpa only [geometric, Raw.matrix_eval, show (1:ℝ)-1/2=1/2 by norm_num] using h
  obtain ⟨μ,hμ⟩ := product_distribution (matrixPoint K) Scaled.placesNorm Scaled.weight matrix_mono
    hq hq' (fun v => (Scaled.weight_pos v).le) (atInfinity K) b hb (matrix_height _ matrix_mono)
  refine ⟨μ, fun A s hs hi => ?_⟩
  have hu := hμ A s hs hi
  rw [show b A*q = (q/2)*Real.log (A.val.toMatrix.rank : ℝ) by unfold b; ring] at hu
  simpa only [geometric, Raw.matrix_eval] using hu

end
end ZilberPink.Spectrum.Local
