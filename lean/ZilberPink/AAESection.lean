import ZilberPink.AAESubmersion
import ZilberPink.AAEDominance

/-!
# Local holomorphic sections through the sampled points
-/

namespace ZilberPink.Precision.Locus

open Filter Separation Coordinates MvPolynomial Module
open scoped Topology
noncomputable section

variable {n m : ℕ} (i : Fin n → Fin m) {y : Vec m} {P : PrimeChart.Spec m} {Q : PrimeChart.Spec n}

def HasSection (y : Vec m) (P : PrimeChart.Spec m) (Q : PrimeChart.Spec n) : Prop :=
  ∃ H : Vec n → Vec m, AnalyticAt ℂ H (y ∘ i) ∧ H (y ∘ i) = y ∧
    ∀ᶠ w in 𝓝 (y ∘ i), w ∈ PrimeChart.locus Q → H w ∈ PrimeChart.locus P ∧ H w ∘ i = w

theorem Chart.hasSection {s : Finset (Fin m)} {p : PolyField m} (C : Chart s p y)
    (hz : ∀ j ∈ s, eval y (p j) = 0) (ho : LocallyOnto i y C.prime Q)
    (hr : ∀ᶠ t in 𝓝 0, finrank ℂ (fderiv ℂ (selectMap i ∘ C.c) t).toLinearMap.range ≤
      finrank ℂ (fderiv ℂ (selectMap i ∘ C.c) 0).toLinearMap.range) : HasSection i y C.prime Q := by
  let f := selectMap i ∘ C.c
  have h₀ : f 0 = y ∘ i := congrArg (selectMap i) C.center
  have hf : AnalyticAt ℂ f 0 := ((selectMap i).analyticAt _).comp C.analytic
  obtain ⟨A,g,hg,hg₀,_,he⟩ := ConstantRank.exists_slice hf hr
  rw [h₀] at hg hg₀
  let l := g ∘ A
  have hl : AnalyticAt ℂ l (y ∘ i) := hg.comp (A.analyticAt _)
  have hl₀ : l (y ∘ i) = 0 := hg₀
  have hlim : Tendsto l (𝓝 (y ∘ i)) (𝓝 0) := hl₀ ▸ hl.continuousAt.tendsto
  let H := C.c ∘ l
  have hH : AnalyticAt ℂ H (y ∘ i) := C.analytic.comp_of_eq hl hl₀
  have hH₀ : H (y ∘ i) = y := (congrArg C.c hl₀).trans C.center
  have hback : Tendsto C.q (𝓝 y) (𝓝 0) := C.zero ▸ C.back.continuousAt.tendsto
  have h : ∀ᶠ v in 𝓝 y, v ∈ PrimeChart.locus C.prime → H (v ∘ i) ∘ i = v ∘ i := by
    filter_upwards [C.recovers,hback.eventually he] with v hv hh hQ
    have hm : C.c (C.q v) = v := hv (fun j hj =>
      sub_eq_zero.mpr ((hQ _ (C.row_mem hz hj)).trans (hz j hj).symm))
    change C.c (C.q v) ∘ i = H (C.c (C.q v) ∘ i) ∘ i at hh
    rw [hm] at hh
    exact hh.symm
  have ht : Tendsto H (𝓝 (y ∘ i)) (𝓝 y) := by simpa only [hH₀] using hH.continuousAt.tendsto
  refine ⟨H,hH,hH₀,?_⟩
  filter_upwards [ho _ h,ht.eventually (C.locus_iff hz),hlim.eventually C.equation] with w hh hP he hw
  obtain ⟨v,hv,hv',rfl⟩ := hh hw
  refine ⟨hP.mpr (fun j hj => ?_),hv hv'⟩
  have hzero := (range_directions _ _).mp ⟨l (v ∘ i),rfl⟩ j hj
  simpa only [values,Pi.add_apply,hz j hj,hzero,zero_add] using congrFun he j

namespace MaximalSystem

variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x : ℕ → Vec n} {z : ℕ → Vec m} {g : ℝ}
    (G : MaximalSystem L u z) (j : Fin n ↪ Fin m)

theorem exact_section (N : MaximalSystem L u (fun a => z a ∘ j)) (hu : Tendsto u (L : Filter ℕ) atTop) :
    ∀ᶠ a in (L : Filter ℕ), HasSection j (z a) (G.prime a) (N.prime a) := by
  filter_upwards [G.exact_onto j N hu,G.system.zero,G.projected_rank j hu] with a ho h₀ hr
  exact (G.chart a).hasSection j h₀ ho (hr.mono fun _ h => h.le)

theorem section_of_residue (N : MaximalSystem L u x) (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ k, Moderate L u g (fun a => x a k)) (hx : Gap L u g x) (hz : Gap L u g z)
    (he : ∀ k, Negligible L u g (fun a => x a k - z a (j k))) :
    ∀ᶠ a in (L : Filter ℕ), HasSection j (z a) (G.prime a) (N.prime a) := by
  filter_upwards [G.projection j N hu hm hx hz he,G.system.zero,G.projected_rank j hu.2] with a ho h₀ hr
  exact (G.chart a).hasSection j h₀ ho.2 (hr.mono fun _ h => h.le)

end MaximalSystem
end
end ZilberPink.Precision.Locus
