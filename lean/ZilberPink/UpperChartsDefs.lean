import ZilberPink.Hodge

/-!
# Holomorphic upper half-plane charts with integral transitions
-/

namespace ZilberPink.Coordinates

open Filter Set
open scoped Topology
noncomputable section

variable {X : Type*} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}

structure UpperCharts (M : ProjectiveModel X n) where
  patch : X → Set X
  covers : ∀ x, x ∈ patch x
  openPatch : ∀ i x, x ∈ patch i → M.Near x (fun y => y ∈ patch i)
  change : X → X → X → Matrix (Fin 2) (Fin 2) ℤ
  id_change : ∀ i x, x ∈ patch i → change i i x = 1
  cocycle : ∀ i j k x, x ∈ patch i → x ∈ patch j → x ∈ patch k →
    change i j x * change j k x = change i k x
  locallyConstant : ∀ i j x, x ∈ patch i → x ∈ patch j →
    M.Near x (fun y => change i j y = change i j x)
  det : ∀ i j x, x ∈ patch i → x ∈ patch j → (change i j x).det = 1
  value : X → X → ℂ
  pos : ∀ i x, x ∈ patch i → 0 < (value i x).im
  analytic : ∀ i d (f : Vec d → X), M.Plot f → f 0 ∈ patch i → AnalyticAt ℂ (value i ∘ f) 0
  mobius : ∀ i j x, x ∈ patch i → x ∈ patch j →
    (change i j x 0 0 : ℂ) * value j x + change i j x 0 1 =
      value i x * ((change i j x 1 0 : ℂ) * value j x + change i j x 1 1)

end
end ZilberPink.Coordinates
