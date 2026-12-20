import ZilberPink.MotionSpectrumImage

/-!
# Simultaneous analyticity of all word traces on a common parameter neighborhood
-/

namespace ZilberPink.ScottMotion

open Set Function Filter Matrix Coordinates PathCover Fuchsian Fuchsian.Infinitesimal
open Equations Equations.Filtered PlaneVariation ConjugateReturn AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r l n : ℕ} {P D : Finset ℂ} {x : punctured P} {y : punctured D} {w : ℂ}
    {A : ℂ → Mat r} {L : Mat r} {S : Set (Path x x)}

variable {s : Vec n} {B : Vec n → ℂ → Mat r}

theorem wordTrace_analytic (hr : ∀ γ ∈ S, AnalyticAt ℂ (fun t => returnMatrix (B t) γ L) s) (b : List S) :
    AnalyticAt ℂ (fun t => wordTrace S (B t) L b) s := by
  have h : AnalyticAt ℂ (fun t => (b.map fun γ : S => returnMatrix (B t) γ.val L).prod) s := by
    induction b with
    | nil => exact analyticAt_const
    | cons c b ih => exact (hr _ c.property).fun_mul ih
  exact ((traceLinearMap (Fin r) ℂ ℂ).toContinuousLinearMap.analyticAt _).comp h

theorem analytic_spectrum {u : Vec n → Vec l} (hu : ContinuousAt u s) (hi : Injective (u s))
    (hp : Finset.univ.image (u s) = P) (hs : S.Finite) (hg : Generates S)
    (ha : ∀ z ∉ P, AnalyticAt ℂ (uncurry B) (s,z))
    (hb : ∀ᶠ t in 𝓝 s, AnalyticOnNhd ℂ (B t) (punctured (Finset.univ.image (u t)))) :
    ∀ᶠ t in 𝓝 s, spectrumAt (Finset.univ.image (u t)) x.val (B t) = range (wordTrace S (B t) 1) ∧
      ∀ b, AnalyticAt ℂ (fun t => wordTrace S (B t) 1 b) t := by
  have hh : ∀ᶠ t in 𝓝 s, ∀ γ ∈ S, AnalyticAt ℂ (fun z => returnMatrix (B z) γ 1) t := by
    apply (eventually_all_finite hs).mpr
    intro γ _
    exact (analytic_framedReturn (A:=uncurry B) (L:=fun _ => 1) γ (fun v => ha _ (γ v).property)
      analyticAt_const (by simp)).eventually_analyticAt
  filter_upwards [hh,hb,hu.eventually (hg.moving hs hi hp)] with t ht hb hm
  exact ⟨spectrumAt_eq_words hm hb (by simp),wordTrace_analytic ht⟩

theorem wordTrace_transport {B : ℂ → Mat r} {N M : Mat r} (hM : M.det ≠ 0)
    (he : ∀ γ ∈ S, returnMatrix A γ L * M = M * returnMatrix B γ N) :
    wordTrace S A L = wordTrace S B N := by
  funext b
  have h : (b.map fun γ : S => returnMatrix A γ.val L).prod * M =
      M * (b.map fun γ : S => returnMatrix B γ.val N).prod := by
    induction b with
    | nil => simp
    | cons c b ih =>
      simp only [List.map_cons,List.prod_cons]
      rw [mul_assoc,ih,← mul_assoc,he c c.property,mul_assoc]
  exact Scott.trace_eq_of_similar ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hM)) h

end
end ZilberPink.ScottMotion
