import ZilberPink.ComparisonMovingPart
import ZilberPink.HeckeDegreeUniform

/-!
# Low equations at points in the arithmetic part of a thin graph

The complex graph only has to be approximated by algebraic pairs
at the sampled point. No global field of definition is needed.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter Precision MvPolynomial
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n m : ℕ} {M : ProjectiveModel X n}

private theorem partial_graph {L : Ultrafilter ℕ} {u : ℕ → ℕ} {j : Fin n} {x : ℕ → X} {z : ℕ → Vec m} {f : X → ℂ}
    (hM : M.StableOverAlgebraics) (hf : IsClosed (M.scalarGraph f)) (hc : Continuous (f ∘ M.value))
    (hu : Tendsto u (L : Filter ℕ) atTop) (hx : ∀ a, x a ∈ M.AlgebraicGraphPart f)
    (G : Locus.MaximalSystem L u z) (i : Fin (n+1) ↪ Fin m)
    (he : ∀ᶠ a in (L : Filter ℕ), M.rep (x a) j ≠ 0 ∧ z a ∘ i = Fin.cons (f (x a)) (M.chart j (x a))) :
    ∀ᶠ a in (L : Filter ℕ), ∀ t ∈ PrimeChart.locus (G.prime a), ∀ y,
      M.rep y j ≠ 0 → Fin.tail (t ∘ i) = M.chart j y → t (i 0) = f y := by
  obtain ⟨E,hE,hm⟩ := hM.partial_equations hf hc j
  have hw (p) (hp : p ∈ E) : ∀ᶠ a in (L : Filter ℕ), rename i p ∈ (G.prime a).asIdeal := by
    apply (G.low_iff hu ((lowHeight_const hu (hE p hp)).rename i)).mpr
    filter_upwards [he] with a ha
    simpa only [eval_rename,ha.2] using (hm _ ha.1).1 (hx a) p hp
  filter_upwards [(eventually_all_finset E).mpr hw] with a ha t ht y hj hy
  apply (hm y hj).2
  intro p hp
  rw [← hy,show Fin.cons (t (i 0)) (Fin.tail (t ∘ i)) = t ∘ i from Fin.cons_self_tail (t ∘ i)]
  exact (eval_rename _ _ _).symm.trans (ht _ (ha p hp))

theorem StableOverAlgebraics.partial_image_equation [IrreducibleSpace X] {f : X → Vec m}
    (hM : M.StableOverAlgebraics) (hf : ∀ i, IsClosed (M.scalarGraph (fun v => f v i))) (hc : Continuous (f ∘ M.value)) :
    ∃ N : ℕ, ∀ (Z : Subvariety X) (x : X), Chow.DefinedOverAlgebraics M.chow (Z : Set X) → x ∈ (Z : Set X) →
      (Z : Set X) ⊆ M.arithmeticClosure {x} → f '' (Z : Set X) ∉ 𝓝 (f x) →
      (∀ i, x ∈ M.AlgebraicGraphPart (fun v => f v i)) →
        ∃ p ∈ tests (Fin m) ((2+M.chartCost Z)^N), p ≠ 0 ∧ eval (f x) p = 0 := by
  obtain ⟨N,hN⟩ := uniform_avoiding_generic hM
    (fun Z x => f '' (Z : Set X) ∉ 𝓝 (f x) ∧ ∀ i, x ∈ M.AlgebraicGraphPart (fun v => f v i))
    (fun _ x b => ∃ p ∈ tests (Fin m) b, p ≠ 0 ∧ eval (f x) p = 0) (by
      intro L u k Z x j hu hk hz hx hp
      obtain ⟨G⟩ := Locus.exists_maximalSystem hu (f ∘ x)
      have hv := AvoidsTests.image_locus_of_low_graph hM hu hk (.of_forall hz) hx
        (fun i {_} H b h => partial_graph hM (hf i) ((continuous_apply i).comp hc) hu (fun a => (hp a).2 i) H b h) G
      filter_upwards [hv,G.system.zero,eventually_all.mpr (fun i => (G.system.low i).eventually_tests)] with a ht he hb
      by_contra! hn
      apply (hp a).1
      filter_upwards [ht,(G.chart a).locus_iff he] with w hw hw'
      apply hw (hw'.mpr ?_)
      intro i hi
      have h : G.p a i = 0 := by
        by_contra hh
        exact hn _ (hb i) hh (he i hi)
      rw [h,map_zero])
  exact ⟨N,fun Z x hZ hx he ht ha => hN _ Z x ((M.chartCost_le_iff hZ _).mp le_rfl) hx he ⟨ht,ha⟩⟩

end
end ZilberPink.Coordinates.ProjectiveModel
