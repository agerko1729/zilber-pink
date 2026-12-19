import ZilberPink.ZLInput
import ZilberPink.ZLInside
import ZilberPink.OptimalGraphEstimates

/-!
# Comparison on optima using the cost of local equations
-/

namespace ZilberPink.Coordinates.Variation

open Filter

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)

theorem optimalGraphEstimates_of_affine (hM : M.StableOverAlgebraics)
    {A : Set X} (hA : Chow.DefinedOverAlgebraics M.chow A) (H : Subvariety X → ℕ)
    (ho : ∀ Z ∈ optima V.data.e (inside A), ¬ Chow.DefinedOverAlgebraics M.chow (Z : Set X) →
      ∃ q : V.MarkedGraph (hM.envelope Z), q.OrdinaryInput Z)
    (hp : ∀ Z : ℕ → Subvariety X,
      (∀ i, Z i ∈ optima V.data.e (inside A) ∧ Chow.DefinedOverAlgebraics M.chow (Z i : Set X)) →
      (∀ i, i + 2 ≤ M.chartCost (Z i)) →
      ∃ (L : Ultrafilter ℕ) (g : ℝ),
        let u := fun i => max (M.chartCost (Z i)) (H (Z i))
        (L : Filter ℕ) ≤ atTop ∧ 0 ≤ g ∧ Nonempty (V.AffineInput L u g Z) ∧
          (Subpower L (M.chartCost ∘ Z) u → Subpower L (H ∘ Z) u)) :
    V.OptimalGraphEstimates hM A M.chartCost H := by
  obtain ⟨f,hf,h⟩ := M.chartCost_height
  refine ⟨hA,⟨f,hf,fun Z _ => h Z⟩,ho,?_⟩
  intro Z hz hb
  obtain ⟨L,g,hl,hg,⟨e⟩,hH⟩ := hp Z hz hb
  have hu : Tendsto (fun i => max (M.chartCost (Z i)) (H (Z i))) (L : Filter ℕ) atTop := by
    apply tendsto_atTop.mpr
    intro t
    filter_upwards [(eventually_ge_atTop t).filter_mono hl] with i hi
    exact (hi.trans ((Nat.le_add_right i 2).trans (hb i))).trans (le_max_left _ _)
  obtain ⟨hc,hd⟩ := e.B.small e.base hu hM
  have hx : ∀ᶠ a in (L : Filter ℕ), e.y a ∈ A :=
    e.base.mem.mono fun a ha => (hz a).1.1 ha.1
  refine ⟨L,g,e.B.Y,hl,hg,?_,e.precision ⟨hg,hu⟩ hM,hc,hH⟩
  exact (e.B.inside_of_defined e.base hu hA hx).and (e.B.contains.and hd)

end ZilberPink.Coordinates.Variation
