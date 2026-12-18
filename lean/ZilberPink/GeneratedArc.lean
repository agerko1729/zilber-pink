import ZilberPink.GenericProjection
import ZilberPink.PrimeProductGraph
import ZilberPink.ProductGraphClosure
import ZilberPink.RationalProducts

/-!
# Lifting arcs to a dominant product of rational groups

Over a suitable point of the generated group, every holomorphic
arc in the group lifts to arcs in the factors of one fixed product.
Determinants remain nonzero near the center, so the lift belongs
to the product graph itself.
-/

namespace ZilberPink.Coordinates.MatrixWords

open Filter Set ProductGraph
open scoped Topology

variable {r : ℕ} {ι : Type} (G : ι → Set (Mat r))

private theorem word_le_generated (hg : ∀ i, RationalGroup (G i)) (l : List ι) :
    word G l ⊆ groupClosure G := by
  induction l with
  | nil => exact singleton_subset_iff.mpr (rational_generated hg).one_mem
  | cons i l ih =>
    rintro _ ⟨S, hS, T, hT, rfl⟩
    exact (rational_generated hg).mul_mem _ (subset_groupClosure hg i hS) _ (ih hT)

private theorem projected (l : List ι) {A : Mat r} (hA : A ∈ affine (word G l)) :
    (fun ij : Fin r × Fin r => A ij.1 ij.2) ∈ MvPolynomial.zeroLocus ℂ
      (MvPolynomial.vanishingIdeal ℂ ((fun x => x ∘ Sum.inr) '' ProductGraph.locus (G ∘ l.get))) := by
  intro p hp
  apply hA p
  intro B hB
  obtain ⟨T, hT, rfl⟩ := (mem_word_iff_tuple G l B).mp hB
  exact hp _ ⟨graph T, ⟨T, hT, rfl⟩, rfl⟩

theorem exists_word_lift (hg : ∀ i, RationalGroup (G i))
    (hp : ∀ i, (vanishing (G i)).IsPrime) :
    ∃ (l : List ι) (B : Mat r), B ∈ groupClosure G ∧
      ∀ f : ℂ → Mat r, f 0 = B → (∀ i j, AnalyticAt ℂ (fun z => f z i j) 0) →
        (∀ᶠ z in 𝓝 0, f z ∈ groupClosure G) →
        ∃ F : Fin l.length → ℂ → Mat r, (∀ i s t, AnalyticAt ℂ (fun z => F i z s t) 0) ∧
          ∀ᶠ z in 𝓝 0, (∀ i, F i z ∈ G (l.get i)) ∧ (List.ofFn (fun i => F i z)).prod = f z := by
  obtain ⟨l, _, hd⟩ := exists_bounded_word (fun i => (hg i).one_mem) hp
  let J := G ∘ l.get
  have hj : ∀ i, RationalGroup (J i) := fun i => hg (l.get i)
  have prime := prime_locus hj (fun i => hp (l.get i))
  obtain ⟨x, ⟨T, hT, rfl⟩, hl⟩ := ZilberPink.Elimination.exists_arc_lift prime Sum.inr Sum.inr_injective
  let B := (List.ofFn T).prod
  have hB : B ∈ word G l := (mem_word_iff_tuple G l B).mpr ⟨T, hT, rfl⟩
  refine ⟨l, B, word_le_generated G hg l hB, fun f hf hfa hfg => ?_⟩
  let v (z : ℂ) (ij : Fin r × Fin r) := f z ij.1 ij.2
  have ha : AnalyticAt ℂ v 0 := analyticAt_pi_iff.mpr fun ij => hfa ij.1 ij.2
  have h₀ : v 0 = graph T ∘ Sum.inr :=
    funext fun ij => congrFun (congrFun hf ij.1) ij.2
  obtain ⟨u, hu, hu₀, he⟩ := hl v ha h₀
    (hfg.mono fun z hz => projected G l (hd.symm ▸ hz.2))
  let F (i : Fin l.length) (z : ℂ) := factors (u z) i
  have hF (i : Fin l.length) (s t : Fin r) : AnalyticAt ℂ (fun z => F i z s t) 0 :=
    analyticAt_pi_iff.mp hu (.inl (i, s, t))
  have hinv : ∀ᶠ z in 𝓝 0, ∀ i, (F i z).det ≠ 0 := by
    apply eventually_all.mpr
    intro i
    have hc : ContinuousAt (F i) 0 :=
      continuousAt_pi.mpr fun s => continuousAt_pi.mpr fun t => (hF i s t).continuousAt
    have hdet : (F i 0).det ≠ 0 := by
      unfold F
      rw [hu₀]
      exact (hj i).det_ne (hT i)
    exact (continuous_id.matrix_det.continuousAt.comp hc).eventually_ne hdet
  refine ⟨F, hF, ?_⟩
  filter_upwards [he, hinv] with z hz hzi
  obtain ⟨hzG, hzP⟩ := mem_of_invertible hj hz.1 hzi
  refine ⟨hzG, hzP.trans ?_⟩
  exact funext fun i => funext fun j => congrFun hz.2 (i, j)

end ZilberPink.Coordinates.MatrixWords
