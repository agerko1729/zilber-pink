import Mathlib.LinearAlgebra.Matrix.Transvection
import ZilberPink.Spectrum.Volumes.Weighted

/-!
# Extending a determinant shift from diagonal matrices

Conjugating a shear by a diagonal matrix can make its operator
cost arbitrarily small. The two diagonal price shifts cancel.
No continuity assumption on the price itself is required.
-/

namespace ZilberPink.Spectrum.Adelic.Operator
open Matrix
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def logCost (G : Matrix ι ι ℂ) : ℝ := Real.log (max 1 (euclideanNorm G))

omit [DecidableEq ι] in
theorem continuous_logCost : Continuous (logCost (ι := ι)) :=
  (continuous_const.max continuous_euclideanNorm).log fun G =>
    (zero_lt_one.trans_le (le_max_left 1 (euclideanNorm G))).ne'

@[simp] theorem logCost_one : logCost (1 : Matrix ι ι ℂ) = 0 := by
  have h : euclideanNorm (1 : Matrix ι ι ℂ) ≤ 1 := by
    apply (complexBound_iff _ zero_le_one).mp
    intro u
    change ∑ i, ‖(1 : Matrix ι ι ℂ).mulVec u i‖^2 ≤ _
    simp
  rw [logCost, max_eq_left h, Real.log_one]

private theorem shrink (i j : ι) (hij : i ≠ j) (c x : ℂ) (H : Matrix ι ι ℂ) :
    let d := fun a => if a = i then x else 1
    diagonal d * (transvection i j c * H) = transvection i j (x*c) * (diagonal d * H) := by
  dsimp only
  ext a b
  by_cases ha : a = i
  · subst a
    simp [diagonal_mul, hij.symm, mul_add, mul_assoc]
  simp [diagonal_mul, ha]

variable (P : Matrix ι ι ℂ → ℝ) (τ s : ℝ)
    (hcost : ∀ G H : Matrix ι ι ℂ, G.det ≠ 0 → H.det ≠ 0 → P (G*H) ≤ P H + τ*logCost G)
    (hdiag : ∀ (d : ι → ℂ) (H : Matrix ι ι ℂ), (diagonal d).det ≠ 0 → H.det ≠ 0 →
      P (diagonal d * H) = P H + s * Real.log ‖(diagonal d).det‖)

include hcost hdiag

private theorem shear_le (i j : ι) (hij : i ≠ j) (c : ℂ) (H : Matrix ι ι ℂ) (hH : H.det ≠ 0) :
    P (transvection i j c * H) ≤ P H := by
  let S := {x : ℂ | P (transvection i j c * H) ≤ P H + τ*logCost (transvection i j (x*c))}
  have hsub : {0}ᶜ ⊆ S := by
    intro x hx
    let d := fun a => if a = i then x else 1
    have hd : (diagonal d).det ≠ 0 := by
      rw [det_diagonal, Finset.prod_ne_zero_iff]
      intro a _
      unfold d
      split
      · exact hx
      exact one_ne_zero
    have he := hcost (transvection i j (x*c)) (diagonal d * H)
      (by simp [hij]) (by rw [det_mul]; exact mul_ne_zero hd hH)
    rw [← shrink i j hij, hdiag d _ hd (by simp [det_mul, hij, hH]), hdiag d H hd hH] at he
    change P _ ≤ _
    linarith only [he]
  have hcont : Continuous (fun x : ℂ => transvection i j (x*c)) := by
    refine continuous_pi fun a => continuous_pi fun b => ?_
    change Continuous (fun x : ℂ => (1 : Matrix ι ι ℂ) a b + if i = a ∧ j = b then x*c else 0)
    split <;> fun_prop
  have hclosed : IsClosed S :=
    isClosed_le continuous_const (continuous_const.add
      (continuous_const.mul (continuous_logCost.comp hcont)))
  have h₀ : (0:ℂ) ∈ S := closure_minimal hsub hclosed (dense_compl_singleton (0:ℂ) 0)
  simpa [S] using h₀

/-- A price with an operator bound and exact diagonal shifts satisfies the
same determinant rule for every invertible matrix. -/
theorem det_shift (G : Matrix ι ι ℂ) (hG : G.det ≠ 0) : P G = P 1 + s*Real.log ‖G.det‖ := by
  have hg : ∀ H : Matrix ι ι ℂ, H.det ≠ 0 → P (G*H) = P H + s*Real.log ‖G.det‖ := by
    apply diagonal_transvection_induction_of_det_ne_zero _ G hG
    · exact fun d hd H hH => hdiag d H hd hH
    · rintro ⟨i,j,hij,c⟩ H hH
      simp only [TransvectionStruct.toMatrix_mk, det_transvection_of_ne i j hij, norm_one,
        Real.log_one, mul_zero, add_zero]
      refine le_antisymm (shear_le P τ s hcost hdiag i j hij c H hH) ?_
      have he := shear_le P τ s hcost hdiag i j hij (-c) (transvection i j c * H)
        (by simp [det_mul, hij, hH])
      rwa [← mul_assoc, transvection_mul_transvection_same i j hij, neg_add_cancel,
        transvection_zero, one_mul] at he
    · intro A B hA hB ha hb H hH
      rw [mul_assoc, ha _ (by rw [det_mul]; exact mul_ne_zero hB hH), hb H hH,
        det_mul, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hA) (norm_ne_zero_iff.mpr hB)]
      ring
  simpa only [mul_one] using hg 1 (by simp)

end
end ZilberPink.Spectrum.Adelic.Operator

/-!
## The determinant rule for a moving hub

A weighted diagonal controls each one-parameter row scaling up to
an additive constant. Its normalized price has a known linear limit.
Convexity of the volume then forces the same slope. Diagonal phase
invariance and elementary row operations give the general case.

This gives the change of basis in §B1 of OpenAI, *Adelic comparison
for tensors and Hodge filtrations*, starting from a finite hub limit.
-/

namespace ZilberPink.Spectrum.Adelic.Evaluation
open NumberField Filter
open scoped Topology
noncomputable section

variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b)
    {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (h : κ → ℝ)
    (v : InfinitePlace K) (X : Raw (Option κ) ℂ)
    (hX : X.val ≠ 0) {c : ℝ}
    (hc : Tendsto (U.hubLog ht hw (Placement.plane h) v X) atTop (𝓝 c))

local notation "A" => Placement.plane h
local notation "L" => U.hubLog ht hw A v
local notation "V" => U.hubVolume ht hw A v
local notation "R" => X.site none
local notation "M" => Matrix R R ℂ

include hd hX hc in
theorem hubVolume_expRow (a : R → ℝ) (t : ℝ) :
    V (X.expRow none a t) = c + (τ/(Fintype.card R:ℝ) * ∑ i, a i)*t := by
  classical
  have hn : 0 < Fintype.card R := by
    obtain ⟨x,_⟩ := Function.ne_iff.mp hX
    exact Fintype.card_pos_iff.mpr ⟨x none⟩
  let C (r : ℝ) := Config.pair (r:ℂ) 0
  have he : ∀ᶠ r in (atTop : Filter ℝ), W (C r) = r := by
    filter_upwards [eventually_gt_atTop 0] with r hr
    simp [C,hd,abs_of_pos hr]
  have hC : Tendsto (fun r => W (C r)) atTop atTop :=
    tendsto_id.congr' (he.mono fun r hr => hr.symm)
  obtain ⟨B,hB⟩ := U.collapsed_expRow ht hw hd A v X hX
  have hb (t : ℝ) : V (X.expRow none a t) ≤ B + (τ/(Fintype.card R:ℝ) * ∑ i, a i)*t := by
    let q := fun i => t*a ((Fintype.equivFin R).symm i)
    have hv := (U.weightedLabel_limit ht hw v C hC q hn).const_add B
    have hq : τ/(Fintype.card R:ℝ) * ∑ i, q i = (τ/(Fintype.card R:ℝ) * ∑ i, a i)*t := by
      simp only [q,← Finset.mul_sum,(Fintype.equivFin R).symm.sum_comp]
      ring
    rw [hq] at hv
    refine le_of_tendsto_of_tendsto (U.expRow_limit ht hw hd A v X hX hc a _) hv ?_
    filter_upwards [he] with r hr
    rw [hr]
    have hu := hB a t r
    change _ ≤ B + Real.log (U.complexPrice ht hw (C r) v (Raw.weightedLabel q)) at hu
    change _ - (r+τ/2)*Real.log (Fintype.card R) ≤ _
    linarith only [hu]
  have h₀ : X.expRow none a 0 = X := by simp [Raw.expRow]; rfl
  have hl := linear_of_convex_bound (U.convex_hubVolume ht hw hd A v X hX hc a) hb t
  simpa only [Complex.ofReal_zero,h₀,show V X = c from hc.limUnder_eq] using hl

variable [DecidableEq (X.site none)]

include hd hX hc in
theorem hubVolume_diagonal (d : R → ℂ) (hn : (Matrix.diagonal d).det ≠ 0) :
    V (X.actRow none (Matrix.diagonal d)) =
      c + τ/(Fintype.card R:ℝ)*Real.log ‖(Matrix.diagonal d).det‖ := by
  have hp (i : R) : 0 < ‖d i‖ := norm_pos_iff.mpr
    (Finset.prod_ne_zero_iff.mp (show (∏ j, d j) ≠ 0 by rwa [← Matrix.det_diagonal]) i (Finset.mem_univ _))
  let a := fun i => Real.log ‖d i‖
  let b := fun i => d i / (‖d i‖:ℂ)
  have hb (i : R) : ‖b i‖ = 1 := by
    unfold b
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hp i),div_self (hp i).ne']
  let Y := X.expRow none a 1
  have he : X.actRow none (Matrix.diagonal d) = Y.replace (fun x => b (x none) * Y.val x) := by
    rw [Raw.actRow_diagonal]
    apply congrArg X.replace
    funext x
    change d (x none) * X.val x =
      d (x none) / (‖d (x none)‖:ℂ) * (Complex.exp (↑(a (x none))*1) * X.val x)
    rw [mul_one, ← Complex.ofReal_exp, show Real.exp (a (x none)) = _ from Real.exp_log (hp _),
      ← mul_assoc,div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (hp _).ne')]
  have hv : V (X.actRow none (Matrix.diagonal d)) = V Y := by
    unfold hubVolume
    congr 1
    funext r
    rw [he]
    unfold hubLog
    rw [U.complex_unitRow ht hw ((A).config r) v Y none b hb]
    rfl
  have hs : Real.log ‖(Matrix.diagonal d).det‖ = ∑ i, a i := by
    rw [Matrix.det_diagonal,norm_prod,Real.log_prod (fun i _ => (hp i).ne')]
  rw [hv,hs]
  simpa only [Complex.ofReal_one,mul_one] using U.hubVolume_expRow ht hw hd h v X hX hc a 1

include hd hX hc in
/-- The row correction depends only on its determinant and the hub dimension. -/
theorem hubLog_determinant (G : M) (hG : G.det ≠ 0) :
    Tendsto (L (X.actRow none G)) atTop
      (𝓝 (c + τ/(Fintype.card R:ℝ)*Real.log ‖G.det‖)) := by
  let p (H : M) := V (X.actRow none H)
  have hl (H : M) (hH : H.det ≠ 0) : Tendsto (L (X.actRow none H)) atTop (𝓝 (p H)) :=
    U.hubVolume_actRow_limit ht hw hd A v X H hH hX hc
  have hu (G H : M) (hg : G.det ≠ 0) (hh : H.det ≠ 0) :
      p (G*H) ≤ p H + τ*Operator.logCost G := by
    have hn : (G*H).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero hg hh
    refine le_of_tendsto_of_tendsto (hl _ hn) ((hl H hh).add_const _) ?_
    refine Eventually.of_forall fun r => ?_
    rw [Raw.actRow_mul]
    letI : DecidableEq ((X.actRow none H).site none) := (inferInstance : DecidableEq R)
    exact U.hubLog_actRow ht hw A v (X.actRow none H) G hg (X.actRow_ne none H hh hX) r
  have hm (d : R → ℂ) (H : M) (hg : (Matrix.diagonal d).det ≠ 0) (hh : H.det ≠ 0) :
      p (Matrix.diagonal d * H) = p H + τ/(Fintype.card R:ℝ)*Real.log ‖(Matrix.diagonal d).det‖ := by
    unfold p
    rw [Raw.actRow_mul]
    letI : DecidableEq ((X.actRow none H).site none) := (inferInstance : DecidableEq R)
    exact U.hubVolume_diagonal ht hw hd h v (X.actRow none H) (X.actRow_ne none H hh hX) (hl H hh) d hg
  have he := Operator.det_shift p τ (τ/(Fintype.card R:ℝ)) hu hm G hG
  have h₁ : p 1 = c := by unfold p; rw [Raw.actRow_one]; exact hc.limUnder_eq
  rw [← h₁, ← he]
  exact hl G hG

end
end ZilberPink.Spectrum.Adelic.Evaluation
