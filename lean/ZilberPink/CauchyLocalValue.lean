import ZilberPink.CauchyChange

/-!
# Analytic values independent of the compactly supported representative
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

namespace CauchySystem

open Energy MeasureTheory
open scoped ContDiff

variable {ι : Type} [Fintype ι] {C : Coeff plane ι} (T : Current C)
  {x : ℂ} {f g : Test plane ι}

variable {u : Fields ι}

theorem Current.value_of_rep (h : ∀ᶠ z in 𝓝 x, Solves C u z) (hf : Represents f u x) :
    T.value u x = T.read f x := by
  have hg : Represents (witness u x) u x := Classical.epsilon_spec (show ∃ g, Represents g u x from ⟨f,hf⟩)
  have he (i) : ∀ᶠ z in 𝓝 x, (witness u x i).val z = ∑ _ : Fin 1, 1 * (f i).val z := by
    filter_upwards [hg i,hf i] with z hz ht
    simp [hz,ht]
  have hh := T.change (fun (_ : Fin 1) (_ : ℂ) => 1) (fun _ => f) (fun _ => analyticAt_const)
    (hg.clear h) (fun _ => hf.clear h) he
  simpa [Current.value] using hh

theorem Current.analytic_value (h : ∀ᶠ z in 𝓝 x, Solves C u z) : AnalyticAt ℂ (T.value u) x := by
  obtain ⟨f,hf⟩ := exists_rep h
  refine (T.analytic (hf.clear h)).congr ?_
  filter_upwards [eventually_eventually_nhds.mpr h,represents_near hf] with z hz he
  exact (T.value_of_rep hz he).symm

theorem Current.value_change {κ : Type} [Fintype κ] (c : κ → ℂ → ℂ) (v : κ → Fields ι)
    (hc : ∀ j, AnalyticAt ℂ (c j) x) (hu : ∀ᶠ z in 𝓝 x, Solves C u z)
    (hv : ∀ j, ∀ᶠ z in 𝓝 x, Solves C (v j) z) (he : ∀ i, ∀ᶠ z in 𝓝 x, u i z = ∑ j, c j z * v j i z) :
    T.value u x = ∑ j, c j x * T.value (v j) x := by
  obtain ⟨f,hf⟩ := exists_rep hu
  choose g hg using fun j => exists_rep (hv j)
  have hk (j) := T.value_of_rep (hv j) (hg j)
  rw [T.value_of_rep hu hf]
  simp only [hk]
  apply T.change c g hc (hf.clear hu) (fun j => (hg j).clear (hv j))
  intro i
  filter_upwards [hf i,he i,eventually_all.mpr (fun j => hg j i)] with z h₁ h₂ h₃
  simp only [h₁,h₂,h₃]

end CauchySystem
end
end ZilberPink.RiemannCover
