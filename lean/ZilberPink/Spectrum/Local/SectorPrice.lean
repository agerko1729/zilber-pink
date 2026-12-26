import ZilberPink.Spectrum.Local.SectorBox
import ZilberPink.ThermalLocal
import ZilberPink.Spectrum.Local.Completion
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Logarithmic prices for matrix sectors

At a fixed placement the exponentiated cost satisfies the
triangle inequality. Zero summands have cost zero even though
the real logarithm in Lean is totalized at zero.

See §H9b of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*. The laws here concern fixed placements.
-/

namespace ZilberPink.Spectrum.Local.Price
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]
  {F : LocalNorm ι K} {q : ℝ} (P : Price F q)

theorem pos {A : Raw ι K} (h : A.val ≠ 0) : 0 < P.val A := by
  obtain ⟨x,hx⟩ : ∃ x, A.val x ≠ 0 := by by_contra! hv; exact h (funext hv)
  exact (Real.rpow_pos_of_pos (F.a.pos hx) _).trans_le (P.lower _ _)

theorem zero (hq : 0 < q) {A : Raw ι K} (h : A.val = 0) : P.val A = 0 := by
  have he : {A with val := fun x => 0 * A.val x} = A := by
    rw [show (fun x => 0 * A.val x) = A.val by rw [h]; ext; simp]
  have hu := P.scale A 0
  rwa [he, map_zero, Real.zero_rpow hq.ne', zero_mul] at hu

theorem power (A : Raw ι K) (n : ℕ) : P.val (A.power n) = (P.val A)^n := by
  induction n with
  | zero => rw [P.relabel (Raw.Relabel.power_zero A), P.one, pow_zero]
  | succ n ih => rw [P.relabel (Raw.Relabel.power_succ A n), P.times, ih, pow_succ]

theorem sum (hq : 0 < q) {α : Type*} (s : Finset α) (A : Raw ι K) (u : α → A.Index → K) :
    P.val {A with val := ∑ i ∈ s, u i} ≤ ∑ i ∈ s, P.val {A with val := u i} := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact (P.zero hq rfl).le
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (P.add A _ _).trans (add_le_add_right ih _)

end
end ZilberPink.Spectrum.Local.Price

namespace ZilberPink.Spectrum.Local.Price
open Thermal Thermal.Matrices Raw
noncomputable section
variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] {q d l p : ℕ}
  (D : κ → Type) [∀ i, Fintype (D i)] (e : (∀ i, D i) ≃ Fin d)
  {t τ : ℝ} (P : Price (LocalNorm.archimedean (ι := Option κ) (RingHom.id ℂ)) t)

private theorem box_pos {B : MatPower q d l p} (h : B ≠ 0) : 0 < P.val (box D e B) := by
  obtain ⟨x,hx⟩ := (box_nonzero_iff D e B).mpr h
  exact P.pos (fun he => hx (congrFun he x))

private theorem box_zero (ht : 0 < t) (B : MatPower q d l p) (h : B = 0) :
    P.val (box D e B) = 0 := by
  apply P.zero ht
  have hn := mt (box_nonzero_iff D e B).mp (not_ne_iff.mpr h)
  push Not at hn
  exact funext hn

private theorem scale_log (ht : 0 < t) (hτ : 0 < τ) {A : MatPower q d l p} (h : A ≠ 0) (b : ℝ) :
    τ/t * Real.log (P.val (box D e ((Real.exp (b/τ) : ℂ) • A))) =
      τ/t * Real.log (P.val (box D e A)) + b := by
  rw [box_scale, P.scale]
  change τ/t * Real.log (‖(Real.exp (b/τ) : ℂ)‖^t * _) = _
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.log_mul (Real.rpow_pos_of_pos (Real.exp_pos _) _).ne' (box_pos D e P h).ne',
    Real.log_rpow (Real.exp_pos _), Real.log_exp]
  field_simp
  ring

private theorem soft_sum (ht : 0 < t) {α : Type*} [Fintype α] (A : α → MatPower q d l p)
    (ha : (∑ i, A i) ≠ 0) :
    Real.exp (Real.log (P.val (box D e (∑ i, A i)))) ≤
      ∑ i, if A i = 0 then 0 else Real.exp (Real.log (P.val (box D e (A i)))) := by
  have he (i) : (if A i = 0 then 0 else Real.exp (Real.log (P.val (box D e (A i))))) =
      P.val (box D e (A i)) := by
    by_cases h : A i = 0
    · rw [if_pos h, box_zero D e P ht _ h]
    rw [if_neg h, Real.exp_log (box_pos D e P h)]
  simp only [he, Real.exp_log (box_pos D e P ha)]
  rw [box_sum]
  exact P.sum ht Finset.univ (box D e 0) (fun i => boxLinear D e (A i))

def localPrice (ht : 0 < t) (hτ : 0 < τ) : LocalPrice q d l τ where
  value _ A := τ/t * Real.log (P.val (box D e A))
  width := τ/t
  pos := div_pos hτ ht
  scalar _ _ ha b := scale_log D e P ht hτ ha b
  tensor p A _ _ := by
    rw [P.relabel (box_power D e A p), P.power, Real.log_pow]
    ring
  project p A x hp := by
    refine mul_le_mul_of_nonneg_left (Real.log_le_log (box_pos D e P hp) ?_) (div_pos hτ ht).le
    rw [box_projection D e A x (Classical.arbitrary κ)]
    exact P.project _ _ _
  addition p A hp := by
    simp only [mul_div_cancel_left₀ _ (div_pos hτ ht).ne']
    exact soft_sum D e P ht A hp

end
end ZilberPink.Spectrum.Local.Price

/-!
## Local prices of constant matrix sectors at a complex place

The price at an entire fixed placement is defined from one
multiplicative functional. Its bound on an arithmetic sector
uses the Frobenius norm before distributing the columns.
-/

namespace ZilberPink.Spectrum.Local
open Thermal Thermal.Matrices Raw Tensor
noncomputable section
variable {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
  {q d l p : ℕ} {K : Type*} [Field K] (D : κ → Type)
  [∀ i, Fintype (D i)] (e : (∀ i, D i) ≃ Fin d)
  (σ : K →+* ℂ) (hd : DenseRange σ)
  (f : Tensor (Option κ) K →+* ℝ) (hf : MonotoneMap (· ≤ ·) f)
  {τ W : ℝ} (hτ : 0 < τ) (hW : 0 ≤ W)
local notation "F" => LocalNorm.archimedean (ι := Option κ) σ
local notation "t" => (τ / (W+τ))

private theorem share_pos (hτ : 0 < τ) (hW : 0 ≤ W) : 0 < t :=
  div_pos hτ (add_pos_of_nonneg_of_pos hW hτ)

private theorem share_le (hτ : 0 < τ) (hW : 0 ≤ W) : t ≤ 1 :=
  (div_le_one (add_pos_of_nonneg_of_pos hW hτ)).mpr (le_add_of_nonneg_left hW)

variable (ψ : Character (r (cost f (LocalNorm.archimedean σ) (τ / (W+τ)))))

def archPrice : LocalPrice q d l τ :=
  Price.localPrice D e
    ((weightedPrice f hf F (share_pos hτ hW) (share_le hτ hW) ψ (archimedean_mask σ)).completion
      (share_pos hτ hW) hd) (share_pos hτ hW) hτ

variable (T : Matrix (Matrices.Index q d) (Matrices.Index l d) K) (c : Counts p l)

theorem archPrice_value :
    (archPrice D e σ hd f hf hτ hW ψ).value p (sector (T.map σ) c) =
      (W+τ) * Real.log (ψ.eval (cloud D e T c)) := by
  let P := weightedPrice f hf F (share_pos hτ hW) (share_le hτ hW) ψ (archimedean_mask σ)
  change τ/t * Real.log ((P.completion (share_pos hτ hW) hd).val (box D e (sector (T.map σ) c))) = _
  rw [show box D e (sector (T.map σ) c) = (cloud D e T c).mapField σ from box_sector _ _ _ _ _,
    Price.completion_val, show τ/t = W+τ by field_simp]
  rfl

theorem cloud_norm : (LocalNorm.archimedean σ).norm (cloud D e T c) = Thermal.frobenius (sector (T.map σ) c) := by
  rw [← box_norm D e, box_sector, LocalNorm.archimedean_norm, LocalNorm.archimedean_norm]
  rfl

theorem archPrice_bound (h : sector (T.map σ) c ≠ 0) :
    (archPrice D e σ hd f hf hτ hW ψ).value p (sector (T.map σ) c) ≤
      W * Real.log (f (ofRaw (cloud D e T c))) + τ * Real.log (Thermal.frobenius (sector (T.map σ) c)) := by
  let A := cloud D e T c
  have ha := (cloud_nonzero_iff D e T c σ).mpr h
  have hv := valid_weighted f hf F (share_pos hτ hW) (share_le hτ hW)
  let a : Regular _ _ := ⟨A, (Tensor.nonzero_iff A).mp ha⟩
  have hp : 0 < ψ.eval A := (ψ.applies a).symm ▸ ψ.positive hv a
  have hu := ((ψ.bounds hv A).2).trans (r_le _ (cost_nonneg f hf _ _))
  have hx : 0 < f (ofRaw A) := (show 0 < f 1 by simp).trans_le (hf _ _ (Tensor.bounded.one ha))
  have hy : 0 < (LocalNorm.archimedean σ).norm A := ((LocalNorm.archimedean σ).pos A).mpr a.2
  have hw := add_pos_of_nonneg_of_pos hW hτ
  rw [archPrice_value, ← cloud_norm D e]
  refine (mul_le_mul_of_nonneg_left (Real.log_le_log hp hu) hw.le).trans_eq ?_
  rw [cost, Real.log_mul (Real.rpow_pos_of_pos hx _).ne' (Real.rpow_pos_of_pos hy _).ne',
    Real.log_rpow hx, Real.log_rpow hy]
  unfold A
  field_simp
  ring

/-- The value at a complex matrix is continuous in the
character, including when the matrix is zero. -/
theorem continuous_archPrice (A : MatPower q d l p) :
    Continuous (fun g => (archPrice D e σ hd f hf hτ hW g).value p A) := by
  let P (g : Character (r (cost f F t))) :=
    (weightedPrice f hf F (share_pos hτ hW) (share_le hτ hW) g (archimedean_mask σ)).completion
      (share_pos hτ hW) hd
  change Continuous (fun g => τ/t * Real.log ((P g).val (box D e A)))
  by_cases hz : (box D e A).val = 0
  · simp only [Price.zero _ (share_pos hτ hW) hz, Real.log_zero, mul_zero]
    exact continuous_const
  exact continuous_const.mul
    ((continuous_weighted_completion σ hd f hf (share_pos hτ hW) (share_le hτ hW) _).log
      (fun g => ((P g).pos hz).ne'))

theorem integrable_archPrice [MeasurableSpace (Character (r (cost f F t)))]
    [BorelSpace (Character (r (cost f F t)))]
    (μ : MeasureTheory.Measure (Character (r (cost f F t)))) [MeasureTheory.IsFiniteMeasure μ]
    (A : MatPower q d l p) :
    MeasureTheory.Integrable (fun g => (archPrice D e σ hd f hf hτ hW g).value p A) μ := by
  haveI := Character.compact (valid_weighted f hf F (share_pos hτ hW) (share_le hτ hW))
  exact (continuous_archPrice D e σ hd f hf hτ hW A).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

end
end ZilberPink.Spectrum.Local
