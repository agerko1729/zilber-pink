import ZilberPink.AAESystem

/-!
# Lifting through deletion of one coordinate on the low loci
-/

namespace ZilberPink.Precision.Locus

open Filter Coordinates MvPolynomial
open scoped Topology

variable {n m : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ}

/-- The image of every neighborhood in the source locus
contains a relative neighborhood in the target locus. -/
def LocallyOnto (i : Fin n → Fin m) (z : Vec m) (P : PrimeChart.Spec m) (Q : PrimeChart.Spec n) : Prop :=
  ∀ U ∈ 𝓝 z, ∀ᶠ w in 𝓝 (z ∘ i), w ∈ PrimeChart.locus Q → ∃ v ∈ U, v ∈ PrimeChart.locus P ∧ v ∘ i = w

theorem MaximalSystem.tail_onto {z : ℕ → Vec (n+1)} (G : MaximalSystem L u z)
    (N : MaximalSystem L u (fun a => Fin.tail (z a))) (hu : Tendsto u (L : Filter ℕ) atTop) :
    ∀ᶠ a in (L : Filter ℕ), LocallyOnto Fin.succ (z a) (G.prime a) (N.prime a) := by
  obtain ⟨b,hb,hp⟩ := exists_common_budget hu G.system.low
  filter_upwards [hp,G.system.zero,N.all_tests hu (subpower_projectionCost (n := n) hu hb)]
    with a h hzero ht U hU
  obtain ⟨K,hK,D,hr,hD,hd,hp⟩ := h
  letI := hK
  let f : ℂ × Vec n → Vec (n+1) := fun y => Fin.cons y.1 y.2
  have hf : Continuous f := continuous_pi fun j =>
    Fin.cases continuous_fst (fun k => (continuous_apply k).comp continuous_snd) j
  have he : f (z a 0,Fin.tail (z a)) = z a := Fin.cons_self_tail _
  have hm : ∀ᶠ t in 𝓝 (z a 0,Fin.tail (z a)), f t ∈ U ∧
      ((∀ i ∈ G.s, eval (f t) (G.p a i) = 0) → f t ∈ PrimeChart.locus (G.prime a)) := by
    have hlim : Tendsto f (𝓝 (z a 0,Fin.tail (z a))) (𝓝 (z a)) := he ▸ hf.continuousAt.tendsto
    filter_upwards [hlim.eventually hU,hlim.eventually ((G.chart a).locus_iff hzero)] with t ht he
    exact ⟨ht,he.mpr⟩
  obtain ⟨V,hV,W,hW,hsub⟩ := mem_nhds_prod_iff.mp hm
  let p := fun j : G.s => G.p a j
  have hz (j : G.s) : eval (Fin.cons (z a 0) (Fin.tail (z a))) (p j) = 0 := by
    rw [Fin.cons_self_tail]
    exact hzero _ j.property
  have hh := roots_of_tests hr hD hd ht p (fun i => hp i) hz hV
  filter_upwards [hh,hW] with y hy hyW hQ
  obtain ⟨w,hw,hf⟩ := hy hQ
  obtain ⟨hv,hv'⟩ := hsub (show (w,y) ∈ V ×ˢ W from ⟨hw,hyW⟩)
  exact ⟨Fin.cons w y,hv,hv' (fun i hi => hf ⟨i,hi⟩),Fin.tail_cons _ _⟩

end ZilberPink.Precision.Locus
