import ZilberPink.SliceWitnessRank
import ZilberPink.LevelReturnLabels

/-!
# A varying first coordinate certifies projection rank drop
-/

namespace ZilberPink.Precision.Locus

open Set Filter Function Coordinates PrimeChart MvPolynomial Separation Module
open scoped Topology
noncomputable section

variable {n d : ℕ} (i : Fin d ↪ Fin n) {t : ℂ} {F : ℂ → Vec n}

theorem vertical_tangent {P : Spec n} {k : Fin n} (hF : AnalyticAt ℂ F t)
    (hm : ∀ᶠ v in 𝓝 t, F v ∈ PrimeChart.locus P)
    (hp : ∀ᶠ v in 𝓝 t, F v ∘ i = F t ∘ i) (hk : ∀ᶠ v in 𝓝 t, F v k = v) :
    ∃ v ∈ zariskiTangent P (F t), v ≠ 0 ∧ v ∘ i = 0 := by
  let v := fderiv ℂ F t 1
  refine ⟨v,(mem_zariskiTangent _ _ _).mpr ?_,?_,?_⟩
  · intro q hq
    let f := fun y : Vec n => eval y q
    have ha : AnalyticAt ℂ f (F t) := AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) q
    have he : f ∘ F =ᶠ[𝓝 t] fun _ => 0 := hm.mono fun _ h => h q hq
    have hd := he.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_comp _ ha.differentiableAt hF.differentiableAt,fderiv_const_apply] at hd
    exact DFunLike.congr_fun hd 1
  · let L : Vec n →L[ℂ] ℂ := ContinuousLinearMap.proj k
    have he : L ∘ F =ᶠ[𝓝 t] id := hk
    have hd := he.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_comp _ L.differentiableAt hF.differentiableAt,L.fderiv,fderiv_id] at hd
    have hv : v k = 1 := DFunLike.congr_fun hd 1
    exact fun h => one_ne_zero (hv.symm.trans (congrFun h k))
  let L := selectMap i
  have he : L ∘ F =ᶠ[𝓝 t] fun _ => F t ∘ i := hp
  have hd := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ L.differentiableAt hF.differentiableAt,L.fderiv,fderiv_const_apply] at hd
  exact DFunLike.congr_fun hd 1

namespace MaximalSystem

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {w : ℕ → Vec n} (N : MaximalSystem I u w)

theorem vertical_of_tests {k : Fin n} {g : ℕ → ℂ → Vec n} {b : ℕ → ℂ}
    (hg : ∀ a, AnalyticAt ℂ (g a) (b a)) (he : ∀ a, g a (b a) = w a)
    (hp : ∀ a, ∀ᶠ v in 𝓝 (b a), g a v ∘ i = g a (b a) ∘ i)
    (hk : ∀ a, ∀ᶠ v in 𝓝 (b a), g a v k = v)
    (hm : ∀ a, ∀ p ∈ tests (Fin n) (u a), eval (w a) p = 0 → ∀ᶠ v in 𝓝 (b a), eval (g a v) p = 0) :
    ∀ᶠ a in (I : Filter ℕ), ∃ v ∈ zariskiTangent (N.prime a) (w a), v ≠ 0 ∧ v ∘ i = 0 := by
  have ht (j) : ∀ᶠ a in (I : Filter ℕ), N.p a j ∈ tests (Fin n) (u a) := by
    obtain ⟨r,hr,hs⟩ := (N.system.low j).exists_budget
    filter_upwards [hr 1,hs] with a ha hb
    exact tests_mono _ (by simpa only [pow_one] using ha) hb
  filter_upwards [eventually_all.mpr ht,N.system.zero] with a ha hz
  have ht : Tendsto (g a) (𝓝 (b a)) (𝓝 (w a)) := (he a) ▸ (hg a).continuousAt.tendsto
  have hy : ∀ᶠ v in 𝓝 (b a), g a v ∈ PrimeChart.locus (N.prime a) := by
    filter_upwards [ht.eventually ((N.chart a).locus_iff hz),
      (eventually_all_finset N.s).mpr (fun j hj => hm a _ (ha j) (hz j hj))] with v h hv
    exact h.mpr hv
  have hv := vertical_tangent i (hg a) hy (hp a) (hk a)
  rwa [he a] at hv

end MaximalSystem
end
end ZilberPink.Precision.Locus
