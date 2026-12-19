import ZilberPink.MovingPicardAffine
import ZilberPink.MovingSamplesSystem

/-!
# Directional coefficients of the pullback linear system
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation Sampling
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}

variable {b : ℕ → X} {h κ g : ℝ} {d m e : ℕ}
    (W : M.SampleWindow L u κ j Z b) (G : ℕ → Vec W.dim → Vec m)

namespace SampleWindow

namespace AffineSystem

variable {W} (D : W.AffineSystem m) (a : ℕ)

def form (i : Fin m) (l : Fin (m+1)) (z : Vec W.dim × Vec W.dim) : ℂ :=
  let f := M.chart j ∘ W.f a
  ∑ k, (eval (f z.1) (D.C a i (l,k)) / eval (f z.1) (D.q a)) * fderiv ℂ f z.1 z.2 k

def Equation (G : Vec W.dim → Vec m) (t : Vec W.dim) : Prop :=
  let f := M.chart j ∘ W.f a
  ∀ v i, eval (f t) (D.q a) * fderiv ℂ G t v i =
    ∑ l, eval (f t) (D.C a i l) * (Fin.cons 1 (G t) : Vec (m+1)) l.1 * fderiv ℂ f t v l.2

theorem affineAt_iff {G : Vec W.dim → Vec m} {t : Vec W.dim} (hq : eval (M.chart j (W.f a t)) (D.q a) ≠ 0) :
    MovingPicard.AffineAt (D.form a) G t ↔ AnalyticAt ℂ G t ∧ D.Equation a G t := by
  unfold MovingPicard.AffineAt Equation
  refine and_congr_right fun _ => forall_congr' fun v => forall_congr' fun i => ?_
  let f := M.chart j ∘ W.f a
  have he : (∑ l, D.form a i l (t,v) * (Fin.cons 1 (G t) : Vec (m+1)) l) =
      (∑ l, eval (f t) (D.C a i l) * (Fin.cons 1 (G t) : Vec (m+1)) l.1 * fderiv ℂ f t v l.2) / eval (f t) (D.q a) := by
    unfold form
    rw [Fintype.sum_prod_type,Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_mul,Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [f]
    ring
  rw [he,eq_div_iff (show eval (f t) (D.q a) ≠ 0 from hq),mul_comm]

theorem analytic_form {t : Vec W.dim} (hf : AnalyticAt ℂ (M.chart j ∘ W.f a) t)
    (hq : eval (M.chart j (W.f a t)) (D.q a) ≠ 0) (v : Vec W.dim) (i : Fin m) (l : Fin (m+1)) :
    AnalyticAt ℂ (D.form a i l) (t,v) := by
  let f := M.chart j ∘ W.f a
  let q := fun z : Vec W.dim × Vec W.dim => (z.2,fderiv ℂ f z.1)
  have hf' : AnalyticAt ℂ q (t,v) :=
    analyticAt_snd.prod (hf.fderiv.comp_of_eq analyticAt_fst rfl)
  let P : Vec W.dim →L[ℂ] (Vec W.dim →L[ℂ] Vec n) →L[ℂ] Vec n := ContinuousLinearMap.apply ℂ (Vec n)
  have hd : AnalyticAt ℂ (fun z : Vec W.dim × Vec W.dim => fderiv ℂ f z.1 z.2) (t,v) :=
    (P.analyticAt_bilinear _).comp hf'
  have hv : AnalyticAt ℂ (fun z : Vec W.dim × Vec W.dim => f z.1) (t,v) :=
    hf.comp_of_eq analyticAt_fst rfl
  have hp (p : JetRing n) : AnalyticAt ℂ (fun z : Vec W.dim × Vec W.dim => eval (f z.1) p) (t,v) :=
    AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp hv) p
  exact Finset.analyticAt_fun_sum _ fun k _ => ((hp _).div (hp _) hq).mul (analyticAt_pi_iff.mp hd k)

theorem bound_form {t : Vec W.dim} {B R : ℝ} (hB : 0 ≤ B)
    (hc : ∀ i l, ‖eval (M.chart j (W.f a t)) (D.C a i l) / eval (M.chart j (W.f a t)) (D.q a)‖ ≤ B)
    (hd : ‖fderiv ℂ (M.chart j ∘ W.f a) t‖ ≤ 8 * W.dim)
    {v : Vec W.dim} (hv : ‖v‖ ≤ R) (i : Fin m) (l : Fin (m+1)) :
    ‖D.form a i l (t,v)‖ ≤ n * (8*W.dim) * B * R := by
  let f := M.chart j ∘ W.f a
  calc
    _ ≤ ∑ k, ‖(eval (f t) (D.C a i (l,k)) / eval (f t) (D.q a)) * fderiv ℂ f t v k‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin n, B * (8*W.dim*R) := by
      refine Finset.sum_le_sum fun k _ => ?_
      rw [norm_mul]
      exact mul_le_mul (hc _ _) ((norm_le_pi_norm (fderiv ℂ f t v) k).trans
        (((fderiv ℂ f t).le_opNorm _).trans (mul_le_mul hd hv (norm_nonneg _) (by positivity)))) (norm_nonneg _) hB
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

end AffineSystem
end SampleWindow
end
end ZilberPink.Coordinates.ProjectiveModel
