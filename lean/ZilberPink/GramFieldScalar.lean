import ZilberPink.GramFieldPatch
import ZilberPink.YWSmooth

namespace ZilberPink.GramField

open Set Function Filter
open scoped Topology
noncomputable section

open Energy Metric MeasureTheory
variable {Ω : Type} [TopologicalSpace Ω] [PreconnectedSpace Ω] {U : Set ℂ} {π : Ω → U}

/-- The comparison constant is chosen using the covering and the
two neighborhoods, before specifying the field. -/
theorem linked (hc : IsCoveringMap π) (hu : IsOpen U) (A B : Patch π) : Link A B := by
  let S := {p | ∃ C : Patch π, p ∈ C.inside ∧ Link A C}
  have hC (C : Patch π) {p : Ω} (hp : p ∈ C.inside) (h : p ∈ S) : Link A C := by
    obtain ⟨Q,hq,hQ⟩ := h
    exact hQ.trans (Link.of_overlap hc hq hp)
  have ho : IsOpen S := isOpen_iff_mem_nhds.mpr fun p ⟨C,hp,hq⟩ =>
    mem_of_superset ((C.open_inside hc).mem_nhds hp) fun _ hz => ⟨C,hz,hq⟩
  have he : IsClosed S := by
    apply isOpen_compl_iff.mp
    rw [isOpen_iff_mem_nhds]
    intro p hp
    obtain ⟨C,hp',_⟩ := exists_patch hc hu (p := p) univ_mem
    exact mem_of_superset ((C.open_inside hc).mem_nhds hp') fun _ hz h => hp ⟨C,hp',hC C hz h⟩
  have hm (Q : Patch π) : Q.chart.lift Q.disk.center ∈ Q.inside := ⟨_,mem_ball_self Q.disk.pos,rfl⟩
  have hall := IsClopen.eq_univ ⟨he,ho⟩ (show S.Nonempty from ⟨_,A,hm A,Link.refl _⟩)
  exact hC B (hm B) (hall.symm ▸ mem_univ _)

theorem oscillation (hc : IsCoveringMap π) (hu : IsOpen U) {x y : Ω} {V W : Set Ω}
    (hV : V ∈ 𝓝 x) (hW : W ∈ 𝓝 y) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (f : Ω → ℝ) (E : ℝ), Bounded π f E →
      (∀ z ∈ V, f z = f x) → (∀ z ∈ W, f z = f y) → |f x-f y| ≤ L*E := by
  obtain ⟨A,_,hA⟩ := exists_patch hc hu hV
  obtain ⟨B,_,hB⟩ := exists_patch hc hu hW
  obtain ⟨L,hL,h⟩ := linked hc hu A B
  refine ⟨L,hL,fun f E hf hx hy => ?_⟩
  have he (C : Patch π) (a : ℝ) (hc : ∀ z ∈ C.chart.region, f z = a) : C.mean f = a := by
    unfold Patch.mean
    rw [integral_congr_ae (C.disk.carried.mono fun z hz => hc _ ⟨z,hz,rfl⟩)]
    simp
  rw [← he A _ (fun z hz => hx z (hA hz)),← he B _ (fun z hz => hy z (hB hz))]
  exact h f E hf

open Hermitian
variable {G : Type} [Group G] (C : FlatCover G Ω)

theorem metric_variation {x y : Ω} {V W : Set Ω} (hV : V ∈ 𝓝 x) (hW : W ∈ 𝓝 y) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (n : ℕ) (ρ : G →* Mat n) (H : FlatMetric C ρ),
      IntegrableOn H.baseDensity C.base → (∀ z ∈ V, H.value z = H.value x) → (∀ z ∈ W, H.value z = H.value y) →
        ∀ v ≠ 0, |logNorm (H.value x) v - logNorm (H.value y) v| ≤ L*Real.sqrt (H.total C.base) := by
  obtain ⟨L,hL,h⟩ := oscillation C.cover C.open_base hV hW
  refine ⟨L*8,by positivity,fun n ρ H hI hx hy v hv => ?_⟩
  let f := fun p => logNorm (H.value p) v
  have hf : Bounded C.proj f (8*Real.sqrt (H.total C.base)) := by
    intro Q
    have he := H.bounded_logField hI Q.disk Q.chart Q.base v hv
    exact ⟨he.1,Q.disk.deviation_approximated he⟩
  rw [mul_assoc]
  exact h f _ hf (fun z hz => congrArg (fun H => logNorm H v) (hx z hz))
    (fun z hz => congrArg (fun H => logNorm H v) (hy z hz))

end
end ZilberPink.GramField
