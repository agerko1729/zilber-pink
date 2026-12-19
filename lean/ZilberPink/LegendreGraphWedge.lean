import ZilberPink.LegendreGraphJet

/-!
# Transferring projective period relations
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open OrbitDescent.Jet

namespace PlaneGraph

def wedge (A B : Mat 2) : ℂ := A 0 0 * B 1 0 - A 1 0 * B 0 0

theorem wedge_mul (A B C : Mat 2) : wedge (A * B) (A * C) = A.det * wedge B C := by
  simp only [wedge,Matrix.det_fin_two,Matrix.mul_apply,Fin.sum_univ_two]
  ring

private theorem wedge_matches {x y z w : ℂ} (hz : z ∈ (Patch.pick x).region)
    (hw : w ∈ (Patch.pick y).region) (T : Mat 2) :
    wedge (T * frame x z) (frame y w) = 0 ↔ Matches T ((Patch.pick x).value z) ((Patch.pick y).value w) := by
  let i := Patch.pick x
  let j := Patch.pick y
  have he : wedge (T * frame x z) (frame y w) =
      i.b z * j.b w * (T 0 0 * i.value z + T 0 1 - j.value w * (T 1 0 * i.value z + T 1 1)) := by
    simp only [wedge,Matrix.mul_apply,Fin.sum_univ_two,frame,legendreFrame,Patch.sol,
      Matrix.cons_val_zero,Matrix.cons_val_one,i,j]
    ring
  rw [he,mul_eq_zero,or_iff_right (mul_ne_zero (i.b_ne hz) (j.b_ne hw)),sub_eq_zero]
  rfl

theorem wedge_iff {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h₁ : f 0 ∉ twice) (h₂ : g 0 ∉ twice) (T : Mat 2) :
    (∀ᶠ t in 𝓝 0, wedge (along T f t) (along 1 g t) = 0) ↔
      ∀ᶠ t in 𝓝 0, Matches T ((Patch.pick (f 0)).value (f t)) ((Patch.pick (g 0)).value (g t)) := by
  apply eventually_congr
  filter_upwards [hf.continuousAt.tendsto.eventually ((Patch.pick _).isOpen.mem_nhds (mem_pick h₁)),
    hg.continuousAt.tendsto.eventually ((Patch.pick _).isOpen.mem_nhds (mem_pick h₂))] with t ht hu
  rw [along,along,one_mul]
  exact wedge_matches ht hu T

variable {I : Type} {x y : ℂ → I → ℂ} {σ : ArithmeticAut} {f g F G : ℂ → ℂ}

theorem transfer (H : ConjugateODE σ.toRingEquiv x y)
    (h : RationalPair σ.toRingEquiv x y f F) (k : RationalPair σ.toRingEquiv x y g G)
    (hf : f 0 ∉ twice) (hg : g 0 ∉ twice) (hF : F 0 ∉ twice) (hG : G 0 ∉ twice)
    {T : Mat 2} (hT : T.det ≠ 0)
    (he : ∀ᶠ t in 𝓝 0, Matches T ((Patch.pick (f 0)).value (f t)) ((Patch.pick (g 0)).value (g t))) :
    ∃ T' : Mat 2, T'.det ≠ 0 ∧
      ∀ᶠ t in 𝓝 0, Matches T' ((Patch.pick (F 0)).value (F t)) ((Patch.pick (G 0)).value (G t)) := by
  let A := partner σ T f F
  let B := partner σ 1 g G
  have ha : A.det ≠ 0 := partner_det σ hT hf hF
  have hb : B.det ≠ 0 := partner_det σ (by simp) hg hG
  have h₁ := along_pair H h hf hF T
  have h₂ := along_pair H k hg hG 1
  have hw : GermPair σ (fun t => wedge (along T f t) (along 1 g t))
      (fun t => wedge (along A F t) (along B G t)) :=
    ((h₁ 0 0).mul (h₂ 1 0)).sub ((h₁ 1 0).mul (h₂ 0 0))
  have ht := hw.zero_iff.mp ((wedge_iff (h.analytic H).1 (k.analytic H).1 hf hg T).mpr he)
  refine ⟨B⁻¹ * A,?_,(wedge_iff (h.analytic H).2 (k.analytic H).2 hF hG _).mp ?_⟩
  · rw [Matrix.det_mul,Matrix.det_nonsing_inv,Ring.inverse_eq_inv]
    exact mul_ne_zero (inv_ne_zero hb) ha
  filter_upwards [ht] with t h'
  have hh := wedge_mul B⁻¹ (along A F t) (along B G t)
  rw [h',mul_zero] at hh
  simpa only [along,← mul_assoc,Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hb)] using hh

end PlaneGraph
end
end ZilberPink.Legendre
