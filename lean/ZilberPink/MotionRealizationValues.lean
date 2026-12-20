import ZilberPink.MotionRealizationCompare
import ZilberPink.MotionReturnTest

/-!
# The ordinary moving trace sets depend only on the Betti character
-/

namespace ZilberPink.ScottMotion

open Set Filter Function Matrix Coordinates Fuchsian
open PlaneVariation Infinitesimal LogDegree AffineLine PathCover Energy.Characters ConjugateReturn
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {x : punctured P}
    {A B : ℂ → Mat r} {V W : Variation (model P) r} {d f : Fin r → ℤ}
    (C : Realization V A) (D : Realization W B) (hA : NormalSplit P A d) (hB : NormalSplit P B f)

open Equations.Filtered

theorem movingValues_eq_of_traces (h : V.EqualLoopTraces W) (γ : Path x x) :
    movingValues C hA γ = movingValues D hB γ := by
  ext t
  constructor
  · rintro ⟨σ,y,e,hy,hs,hm,ht⟩
    exact ⟨σ,y,e,hy,hs,hm,(moved_trace_eq C D hA hB σ e hy h _).symm.trans ht⟩
  rintro ⟨σ,y,e,hy,hs,hm,ht⟩
  exact ⟨σ,y,e,hy,hs,hm,(moved_trace_eq C D hA hB σ e hy h _).trans ht⟩

theorem movingValues_eq (E : Realization V B) (γ : Path x x) :
    movingValues C hA γ = movingValues E hB γ :=
  movingValues_eq_of_traces C E hA hB (fun _ _ => rfl) γ

theorem countableMotion_iff_values :
    CountableMotion C hA x ↔ ∀ γ : Path x x, (movingValues C hA γ).Countable := by
  constructor
  · intro h γ
    obtain ⟨K,hK,ht⟩ := h (.fromPath (.mk γ))
    refine hK.mono ?_
    rintro _ ⟨σ,y,e,hy,hs,hm,rfl⟩
    exact ht σ y e hy hs hm
  intro h g
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  subst g
  exact ⟨_,h γ,fun σ y e hy hs hm => ⟨σ,y,e,hy,hs,hm,rfl⟩⟩

theorem countableMotion_iff (h : V.EqualLoopTraces W) :
    CountableMotion C hA x ↔ CountableMotion D hB x := by
  rw [countableMotion_iff_values,countableMotion_iff_values]
  simp only [movingValues_eq_of_traces C D hA hB h]

theorem countableTraces_iff_one : CountableTraces V x ↔ CountableMotion C hA x :=
  ⟨fun h => h _ _ C hA,fun h _ _ R hn => (countableMotion_iff C R hA hn (fun _ _ => rfl)).mp h⟩

theorem omitsDisks_iff_one : OmitsDisks V x ↔ ∃ S, DetectsTraces x r S ∧ ∀ γ ∈ S,
    ¬ FillsDisk (movingValues C hA γ) (V.loopMatrices (classicalLine P) x (.fromPath (.mk γ))).trace := by
  refine ⟨fun h => h _ _ C hA,?_⟩
  rintro ⟨S,hS,ht⟩ _ _ R hn
  refine ⟨S,hS,fun γ hγ => ?_⟩
  rw [← movingValues_eq_of_traces C R hA hn (fun _ _ => rfl)]
  exact ht γ hγ

include C D hA hB in
theorem omitsDisks_of_traces (h : V.EqualLoopTraces W) : OmitsDisks V x ↔ OmitsDisks W x := by
  rw [omitsDisks_iff_one C hA,omitsDisks_iff_one D hB]
  have hh (γ : Path x x) : (V.loopMatrices (classicalLine P) x (.fromPath (.mk γ))).trace =
      (W.loopMatrices (classicalLine P) x (.fromPath (.mk γ))).trace := by
    rw [V.loopMatrices_path,W.loopMatrices_path]
    exact h _ _
  simp only [movingValues_eq_of_traces C D hA hB h,hh]

end
end ZilberPink.ScottMotion
