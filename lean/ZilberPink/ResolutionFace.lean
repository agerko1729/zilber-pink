import ZilberPink.ResolutionLocal
import ZilberPink.ResolutionSelect

/-!
# Lifting to a punctured coordinate face with constant vanishing tests
-/

namespace ZilberPink.ComplexGerms

open Set Function Filter Coordinates
open scoped Topology
noncomputable section

variable {n : ℕ} {x : Vec n} {F : Ultrafilter (Vec n)}

namespace Resolution

theorem exists_simple_lift (hF : (F : Filter (Vec n)) ≤ 𝓝 x)
    {ι : Type} [Finite ι] (a : ι → Vec n → ℂ) (ha : ∀ i, AnalyticAt ℂ (a i) x) :
    ∃ (k : ℕ) (g : Vec k → Vec n), k ≤ n ∧ AnalyticAt ℂ g 0 ∧ g 0 = x ∧
      (F : Filter (Vec n)) ≤ map g (𝓝[toric k] 0) ∧ ∀ i, Simple (a i ∘ g) := by
  obtain ⟨C,hC⟩ := exists_chart hF a ha
  obtain ⟨G,hG,he⟩ := lift_ultra C.lifts
  obtain ⟨k,g,hk,hg,h₀,hl,hs⟩ := face G hG
  refine ⟨k,C.g ∘ g,hk,C.analytic.comp_of_eq hg h₀,(congrArg C.g h₀).trans C.center,?_,
    fun i => (hC i).pull g hg h₀ hs⟩
  rw [← map_map]
  exact he.ge.trans (map_mono hl)

end Resolution

theorem exists_punctured_lift (hF : (F : Filter (Vec n)) ≤ 𝓝 x)
    (A : Finset (Vec n → ℂ)) (ha : ∀ f ∈ A, AnalyticAt ℂ f x) :
    ∃ (k : ℕ) (g : Vec k → Vec n), k ≤ n ∧ AnalyticAt ℂ g 0 ∧ g 0 = x ∧
      (F : Filter (Vec n)) ≤ map g (𝓝[{t | ∀ i, t i ≠ 0}] 0) ∧
      ∀ f ∈ A, (∀ᶠ y in 𝓝 0, f (g y) = 0) ∨
        (∀ᶠ y in 𝓝 0, (∀ i, y i ≠ 0) → f (g y) ≠ 0) := by
  obtain ⟨k,g,hk,hg,h₀,hl,hs⟩ := Resolution.exists_simple_lift hF (fun f : ↥A => f.val)
    (fun f => ha f.val f.property)
  refine ⟨k,g,hk,hg,h₀,hl,fun f hf => ?_⟩
  rcases hs ⟨f,hf⟩ with hz|⟨a,h⟩
  · exact .inl hz
  exact .inr (h.near_ne.mono fun _ hy ht => hy.mpr fun i _ => ht i)

end
end ZilberPink.ComplexGerms
