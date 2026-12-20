import ZilberPink.HeckeExcessFree
import ZilberPink.HeckeDriveSheet

/-!
# Independent modular functions on distinct boundary circles

If a holomorphic identity holds among fractional linear
translates, it holds on the whole product of modular value
sets unless two of the input boundary circles agree.
-/

namespace ZilberPink.Legendre.HeckeExcess

open Filter Function Set Coordinates Complex
open scoped Topology
noncomputable section
variable {k : ℕ} {x : ℂ} (M : Fin k → Mat 2) (f : ℂ → ℂ) (b : Vec k)

def mix (s : Finset (Fin k)) (z : ℂ) : Vec k :=
  fun i => if i ∈ s then f (run (M i) z) else f (b i)

variable {M f b}

theorem analytic_mix (hf : CM.Modular f) {s : Finset (Fin k)} (hx : x ∈ region M s) :
    AnalyticAt ℂ (mix M f b s) x := by
  apply analyticAt_pi_iff.mpr
  intro i
  by_cases hi : i ∈ s
  · simp only [mix,hi,↓reduceIte]
    exact (hf.analytic _ (hx _ hi).2).comp (regular (hx _ hi).1)
  simp only [mix,hi,↓reduceIte]
  exact analyticAt_const

theorem independent (hf : CM.Modular f) (hb : ∀ i, 0 < (b i).im)
    (hd : ∀ i, (M i).det ≠ 0) (hx : ∀ i, x ∈ upper (M i))
    (hr : ∀ i j, i ≠ j → ¬ RealMap (M j*(M i)⁻¹))
    {P : Vec k → ℂ} (hP : ∀ y, AnalyticAt ℂ P y)
    (he : ∀ᶠ z in 𝓝 x, P (fun i => f (run (M i) z)) = 0) : P (f ∘ b) = 0 := by
  have aux (s : Finset (Fin k)) : (∀ᶠ z in 𝓝 x, P (mix M f b s z) = 0) → P (f ∘ b) = 0 := by
    induction s using Finset.strongInduction with
    | H s ih =>
      intro he
      rcases s.eq_empty_or_nonempty with hs|hs
      · subst s
        exact he.self_of_nhds
      have h₀ : x ∈ region M s := fun i _ => hx i
      obtain ⟨z,hz,i,hi,hu,hv,ht⟩ := exists_edge M s h₀ hs (fun i _ => hd i) (fun i _ j _ => hr i j)
      apply ih (s.erase i) (Finset.erase_ssubset hi)
      have hc : component M s x ⊆ region M s := connectedComponentIn_subset _ _
      have ha (U : Finset (Fin k)) (t : ℂ) (h : t ∈ region M U) : AnalyticAt ℂ (P ∘ mix M f b U) t :=
        (hP _).comp (analytic_mix hf h)
      have hg : AnalyticOnNhd ℂ (P ∘ mix M f b s) (component M s x) := fun t h => ha _ _ (hc h)
      have h' := hg.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const isPreconnected_connectedComponentIn
        (mem_connectedComponentIn h₀) he
      apply free_coordinate hf h₀ hz hi (hd i) hu hv ht (hb i) (g:=P ∘ mix M f b (s.erase i))
      · rintro t (rfl|hh)
        · exact ha _ _ (fun j hj => ht j (Finset.mem_erase.mp hj).2 (Finset.mem_erase.mp hj).1)
        exact ha _ _ (fun j hj => hc hh j (Finset.mem_erase.mp hj).2)
      intro t ht he
      have hm : mix M f b (s.erase i) t = mix M f b s t := by
        funext j
        by_cases hj : j = i
        · subst j; simp [mix,hi,he]
        simp [mix,hj]
      exact (congrArg P hm).trans (h' ht)
  apply aux Finset.univ
  have h (z) : mix M f b Finset.univ z = fun i => f (run (M i) z) := by funext i;simp [mix]
  simpa only [h] using he

theorem value_modular : CM.Modular HeckeDrive.value :=
  ⟨fun _ h => (Delta.modular_J.analytic _ h).add analyticAt_const,
    fun _ h => congrArg (· + 768) (Delta.modular_J.inv _ h),
    fun _ h => congrArg (· + 768) (Delta.modular_J.shift _ h)⟩

end
end ZilberPink.Legendre.HeckeExcess
