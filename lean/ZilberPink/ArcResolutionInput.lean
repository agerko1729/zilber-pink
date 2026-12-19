import ZilberPink.MixedImageAnalytic
import ZilberPink.ResolutionLift

/-!
# Resolving analytic equations on punctured parameter charts
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open ComplexGerms Module
variable {n k : ℕ} {x : Vec n} {S : Set (Vec n)}

namespace ArcResolution

def torus (n : ℕ) := {t : Vec n | ∀ i, t i ≠ 0}

theorem dense_torus : Dense (torus n) := by
  refine (dense_pi (univ : Set (Fin n)) (fun _ _ => dense_compl_singleton (0:ℂ))).mono ?_
  exact fun _ h i => h i (mem_univ _)

theorem open_torus : IsOpen (torus n) := by
  unfold torus
  rw [setOf_forall]
  exact isOpen_iInter_of_finite (fun i => isOpen_ne_fun (continuous_apply i) continuous_const)

theorem zeros_torus (t : Vec n) : ZerosAt (torus n)ᶜ t := by
  classical
  let f := fun v : Vec n => ∏ i, v i
  have ha : AnalyticAt ℂ f t := Finset.analyticAt_fun_prod _ fun i _ => analyticAt_pi_iff.mp analyticAt_id i
  apply (ZerosAt.zero ha).congr
  exact Eventually.of_forall fun _ => by simp [f,torus,Finset.prod_eq_zero_iff]

/-- The local statement only concerns a finite family of scalar analytic germs. -/
def Resolves : Prop := ∀ {n} {x : Vec n} {F : Ultrafilter (Vec n)}, (F : Filter _) ≤ 𝓝 x →
  ∀ (A : Finset (Vec n → ℂ)), (∀ f ∈ A, AnalyticAt ℂ f x) →
    ∃ (k : ℕ) (g : Vec k → Vec n), k ≤ n ∧ AnalyticAt ℂ g 0 ∧ g 0 = x ∧
      (F : Filter _) ≤ Filter.map g (𝓝[torus k] 0) ∧
      ∀ f ∈ A, (∀ᶠ y in 𝓝 0, f (g y) = 0) ∨ (∀ᶠ y in 𝓝 0, y ∈ torus k → f (g y) ≠ 0)

end ArcResolution
end
end ZilberPink.Coordinates
