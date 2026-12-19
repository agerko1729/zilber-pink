import ZilberPink.MovingSamplesTest
import ZilberPink.AdherenceChart

/-!
# Continuation of agreement with the transported flag

A polynomial multiple of the frame determinant may be any
nowhere-vanishing analytic scalar. This retains the
nonvanishing condition when the frame is written by clearing
denominators.
-/

namespace ZilberPink.Coordinates.WeightEstimate

open Filter Set ComplexGerms MvPolynomial Tensor
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r d m : ℕ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {w : ℤ}
    {H F : Vec d → Mat r} {G : Vec d → Vec m} {x : Vec d} {U : Set (Vec d)}

theorem continues_flag (ho : IsOpen U) (hc : IsPreconnected U) (hx : x ∈ U)
    (hH : ∀ t ∈ U, MarkedSource w a Q H t) (hF : ∀ i j, AnalyticOnNhd ℂ (fun t => F t i j) U)
    (hd : ∀ t ∈ U, (F t).det ≠ 0) (hg : ∀ᶠ t in 𝓝 x, ∀ p, step a (F t) p = step a (H t) p) :
    ∀ t ∈ U, ∀ p, step a (F t) p = step a (H t) p := by
  let T := {t | ∀ p, step a (F t) p = step a (H t) p}
  have hT (y) (hy : y ∈ U) : ZerosAt T y := by
    obtain ⟨B,hB,h⟩ := (hH y hy).frame
    have ha := analyticAt_flagMatch a (fun i j => hF i j y hy)
      (fun i j => analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hB i) j)
    apply (ZerosAt.iInter (fun i => ZerosAt.zero (analyticAt_pi_iff.mp ha i))).congr
    filter_upwards [h,ho.eventually_mem hy] with z hz hm
    change _ ↔ ∀ p, step a (F z) p = step a (H z) p
    simp only [mem_iInter,mem_setOf_eq,← hz.2,← flagMatch_eq_zero a (hd z hm) hz.1,funext_iff,Pi.zero_apply]
  exact (AttachedChart.propagate hc hT hx hg).trans interior_subset

theorem continues_frame (S : Fin r × Fin r → MvPolynomial (Fin m) ℤ)
    (ho : IsOpen U) (hc : IsPreconnected U) (hx : x ∈ U)
    (hH : ∀ t ∈ U, MarkedSource w a Q H t) (hG : AnalyticOnNhd ℂ G U)
    (p : MvPolynomial (Fin m) ℂ) (q : Vec d → ℂ) (hq : AnalyticOnNhd ℂ q U) (hn : ∀ t ∈ U, q t ≠ 0)
    (he : ∀ᶠ t in 𝓝 x, (frameValue S (G t)).det * eval (G t) p = q t ∧
      ∀ i, step a (frameValue S (G t)) i = step a (H t) i) :
    ∀ t ∈ U, (frameValue S (G t)).det ≠ 0 ∧ ∀ i, step a (frameValue S (G t)) i = step a (H t) i := by
  let F := frameValue S ∘ G
  have ha (p : MvPolynomial (Fin m) ℂ) : AnalyticOnNhd ℂ (fun t => eval (G t) p) U := fun t ht =>
    AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp (hG t ht)) p
  have hF (i j) : AnalyticOnNhd ℂ (fun t => F t i j) U := by
    simpa only [eval_map,F,Function.comp_apply,frameValue] using ha (map (Int.castRingHom ℂ) (S (i,j)))
  have hf : AnalyticOnNhd ℂ (fun t => (F t).det * eval (G t) p) U := by
    intro t ht
    apply AnalyticAt.mul _ (ha _ _ ht)
    simp_rw [Matrix.det_apply']
    apply Finset.analyticAt_fun_sum
    intro σ _
    apply AnalyticAt.mul analyticAt_const
    exact Finset.analyticAt_fun_prod _ fun i _ => hF _ _ _ ht
  have hd (t) (ht : t ∈ U) : (F t).det ≠ 0 := by
    have h := hf.eqOn_of_preconnected_of_eventuallyEq hq hc hx (he.mono fun _ h => h.1) ht
    intro h'
    apply hn t ht
    change (F t).det * eval (G t) p = q t at h
    rw [h',zero_mul] at h
    exact h.symm
  exact fun t ht => ⟨hd t ht,continues_flag ho hc hx hH hF hd (he.mono fun _ h => h.2) t ht⟩

end
end ZilberPink.Coordinates.WeightEstimate
