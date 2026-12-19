import ZilberPink.AAESection
import ZilberPink.ZOComparisonPrime

/-!
# Surjectivity on Zariski tangent spaces at the representatives
-/

namespace ZilberPink.Precision.Locus

open Filter Separation Coordinates MvPolynomial PrimeChart
open scoped Topology

variable {n m : ℕ} {p : PolyField m} {s : Finset (Fin m)} {x : Vec m}
    (C : Chart s p x) (hz : ∀ j ∈ s, eval x (p j) = 0)

include hz in
theorem Chart.zariskiTangent_eq : zariskiTangent C.prime x = (fderiv ℂ C.c 0).toLinearMap.range := by
  ext v
  exact (mem_zariskiTangent _ _ _).trans ((C.tangent_iff hz v).symm.trans (C.tangent v).symm)

include hz in
theorem Chart.eventually_locus : ∀ᶠ t in 𝓝 0, C.c t ∈ PrimeChart.locus C.prime := by
  have ht : Tendsto C.c (𝓝 0) (𝓝 x) := by simpa only [C.center] using C.analytic.continuousAt.tendsto
  filter_upwards [ht.eventually (C.locus_iff hz),C.equation] with t h he
  refine h.mpr fun j hj => ?_
  have hu := (range_directions s _).mp ⟨t,rfl⟩ j hj
  simpa only [values,Pi.add_apply,hz j hj,hu,zero_add] using congrFun he j

include hz in
private theorem maps_tangent {F : Vec m → Vec n} (hf : AnalyticAt ℂ F x) {P : Spec n}
    (h : ∀ᶠ y in 𝓝 x, y ∈ PrimeChart.locus C.prime → F y ∈ PrimeChart.locus P)
    {v : Vec m} (hv : v ∈ zariskiTangent C.prime x) :
    fderiv ℂ F x v ∈ zariskiTangent P (F x) := by
  rw [C.zariskiTangent_eq hz] at hv
  obtain ⟨w,rfl⟩ := hv
  apply (mem_zariskiTangent _ _ _).mpr
  intro q hq
  let f := fun y : Vec n => eval y q
  have ha : AnalyticAt ℂ f ((F ∘ C.c) 0) := AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) q
  have ht : Tendsto C.c (𝓝 0) (𝓝 x) := by simpa only [C.center] using C.analytic.continuousAt.tendsto
  have he : f ∘ (F ∘ C.c) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [ht.eventually h,C.eventually_locus hz] with t h hv
    exact h hv q hq
  have hd := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ ha.differentiableAt (hf.comp_of_eq C.analytic C.center).differentiableAt,
    fderiv_comp _ (C.center.symm ▸ hf.differentiableAt) C.analytic.differentiableAt,
    Function.comp_apply,C.center,fderiv_const_apply] at hd
  exact DFunLike.congr_fun hd w

namespace MaximalSystem

variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {z : ℕ → Vec m}
    (G : MaximalSystem L u z) (j : Fin n ↪ Fin m)

theorem exact_tangent_projection (N : MaximalSystem L u (fun a => z a ∘ j)) (hu : Tendsto u (L : Filter ℕ) atTop) :
    ∀ᶠ a in (L : Filter ℕ), (zariskiTangent (G.prime a) (z a)).map (selectMap j).toLinearMap =
      zariskiTangent (N.prime a) (z a ∘ j) := by
  filter_upwards [G.exact_section j N hu,N.exact_projection_mem G j hu (.of_forall fun _ => rfl),
    G.system.zero,N.system.zero] with a hs hp hg hn
  let π := selectMap j
  let C := N.chart a
  let x := z a ∘ j
  obtain ⟨H,hH,h₀,h⟩ := hs
  apply le_antisymm
  · rintro _ ⟨w,hw,rfl⟩
    have hv (y : Vec m) (hy : y ∈ PrimeChart.locus (G.prime a)) : π y ∈ PrimeChart.locus (N.prime a) :=
fun q hq => (eval_rename j y q).symm.trans (hy _ (hp q hq))
    have he := maps_tangent (G.chart a) hg (π.analyticAt _) (.of_forall hv) hw
    rw [π.fderiv] at he
    exact he
  intro v hv
  have hh := maps_tangent C hn hH (h.mono fun _ h hy => (h hy).1) hv
  rw [h₀] at hh
  refine ⟨fderiv ℂ H x v,hh,?_⟩
  rw [show N.prime a = C.prime from rfl,C.zariskiTangent_eq hn] at hv
  obtain ⟨w,rfl⟩ := hv
  have ht : Tendsto C.c (𝓝 0) (𝓝 x) := by simpa only [C.center] using C.analytic.continuousAt.tendsto
  have he : π ∘ (H ∘ C.c) =ᶠ[𝓝 0] C.c := by
    filter_upwards [ht.eventually h,C.eventually_locus hn] with t h hv
    exact (h hv).2
  have hd := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ π.differentiableAt (hH.comp_of_eq C.analytic C.center).differentiableAt,π.fderiv,
    fderiv_comp _ (C.center.symm ▸ hH.differentiableAt) C.analytic.differentiableAt,C.center] at hd
  exact DFunLike.congr_fun hd w

theorem tangent_projection {x : ℕ → Vec n} {g : ℝ} (N : MaximalSystem L u x)
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ k, Moderate L u g (fun a => x a k)) (hx : Gap L u g x) (hz : Gap L u g z)
    (he : ∀ k, Negligible L u g (fun a => x a k - z a (j k))) :
    ∀ᶠ a in (L : Filter ℕ), (zariskiTangent (G.prime a) (z a)).map (selectMap j).toLinearMap =
      zariskiTangent (N.prime a) (z a ∘ j) := by
  obtain ⟨A⟩ := exists_maximalSystem hu.2 (fun a => z a ∘ j)
  filter_upwards [N.eq_of_residue A hu hm hx (hz.select j) he,G.exact_tangent_projection j A hu.2]
    with a h he
  rwa [h]

end MaximalSystem
end ZilberPink.Precision.Locus
