import Mathlib.Analysis.Analytic.Constructions
import ZilberPink.Base

/-!
# Building charts by adjoining one coordinate

Coordinates projected by the index list give the local parameters,
centered at zero. Adding an unrestricted coordinate adds one parameter.
Adding a coordinate given by an analytic graph preserves the number
of parameters.
-/

namespace ZilberPink.Coordinates

open Filter
open scoped Topology

variable {n d : ℕ}

/-- A holomorphic parametrization of a subset near its
central tuple, with inverse given by a coordinate projection. -/
structure LocalChart (A : Set (Vec n)) (x : Vec n) (d : ℕ) where
  idx : Fin d → Fin n
  g : Vec d → Vec n
  analytic : AnalyticAt ℂ g 0
  center : g 0 = x
  coords : ∀ᶠ t in 𝓝 (0 : Vec d), g t ∘ idx = x ∘ idx + t
  lands : ∀ᶠ t in 𝓝 (0 : Vec d), g t ∈ A
  recover : ∀ᶠ y in 𝓝 x, y ∈ A → g (y ∘ idx - x ∘ idx) = y

theorem analyticAt_tail (t : Vec (n + 1)) :
    AnalyticAt ℂ (fun s : Vec (n + 1) => Fin.tail s) t :=
  analyticAt_pi_iff.mpr fun j => analyticAt_pi_iff.mp analyticAt_id j.succ

private theorem analyticAt_cons {u : Vec d → ℂ} {v : Vec d → Vec n}
    (hu : AnalyticAt ℂ u 0) (hv : AnalyticAt ℂ v 0) :
    AnalyticAt ℂ (fun t => (Fin.cons (u t) (v t) : Vec (n + 1))) 0 :=
  analyticAt_pi_iff.mpr fun j => Fin.cases hu (analyticAt_pi_iff.mp hv) j

namespace LocalChart

/-- The empty tuple has a zero-dimensional chart. -/
def empty {A : Set (Vec 0)} {x : Vec 0} (hx : x ∈ A) : LocalChart A x 0 where
  idx := id
  g := fun _ => x
  analytic := analyticAt_const
  center := rfl
  coords := Eventually.of_forall fun _ => Subsingleton.elim _ _
  lands := Eventually.of_forall fun _ => hx
  recover := Eventually.of_forall fun _ _ => Subsingleton.elim _ _

variable {z : ℂ} {x : Vec n} {A : Set (Vec n)} {B : Set (Vec (n + 1))}
    (c : LocalChart A x d)

/-- Use the unrestricted leading coordinate as a new parameter. -/
noncomputable def withFree (hf : ∀ (w : ℂ) (y : Vec n), Fin.cons w y ∈ B ↔ y ∈ A) :
    LocalChart B (Fin.cons z x) (d + 1) where
  idx := Fin.cons 0 (fun i => (c.idx i).succ)
  g := fun t => Fin.cons (z + t 0) (c.g (Fin.tail t))
  analytic := analyticAt_cons (analyticAt_const.fun_add (analyticAt_pi_iff.mp analyticAt_id 0))
    (c.analytic.comp_of_eq (analyticAt_tail 0) rfl)
  center := by
    change (Fin.cons (z + 0) (c.g 0) : Vec (n + 1)) = Fin.cons z x
    rw [add_zero, c.center]
  coords := by
    have ht : Tendsto (fun t : Vec (d + 1) => Fin.tail t) (𝓝 0) (𝓝 0) :=
      (analyticAt_tail 0).continuousAt
    filter_upwards [ht.eventually c.coords] with t he
    funext i
    exact Fin.cases rfl (fun k => congrFun he k) i
  lands := by
    have ht : Tendsto (fun t : Vec (d + 1) => Fin.tail t) (𝓝 0) (𝓝 0) :=
      (analyticAt_tail 0).continuousAt
    exact (ht.eventually c.lands).mono fun t hl => (hf _ _).mpr hl
  recover := by
    have ht : Tendsto (fun y : Vec (n + 1) => Fin.tail y) (𝓝 (Fin.cons z x)) (𝓝 x) :=
      (analyticAt_tail (Fin.cons z x)).continuousAt
    filter_upwards [ht.eventually c.recover] with y hy hs
    rw [← Fin.cons_self_tail y] at hs
    have he := hy ((hf _ _).mp hs)
    change Fin.cons (z + (y 0 - z)) (c.g (Fin.tail y ∘ c.idx - x ∘ c.idx)) = y
    rw [he, add_sub_cancel, Fin.cons_self_tail]

/-- Lift the chart of the tail to an analytic graph. -/
noncomputable def withGraph {f : Vec n → ℂ} (ha : AnalyticAt ℂ f x)
    (h₀ : f x = z) (hf : ∀ᶠ t : ℂ × Vec n in 𝓝 (z, x),
      Fin.cons t.1 t.2 ∈ B ↔ t.2 ∈ A ∧ t.1 = f t.2) :
    LocalChart B (Fin.cons z x) d where
  idx := fun i => (c.idx i).succ
  g := fun t => Fin.cons (f (c.g t)) (c.g t)
  analytic := analyticAt_cons (ha.comp_of_eq c.analytic c.center) c.analytic
  center := by rw [c.center, h₀]
  coords := c.coords
  lands := by
    have ht : Tendsto (fun t => (f (c.g t), c.g t)) (𝓝 0) (𝓝 (z, x)) := by
      have hh := ((ha.comp_of_eq c.analytic c.center).continuousAt.prodMk c.analytic.continuousAt)
      simpa only [ContinuousAt, Function.comp_apply, c.center, h₀] using hh
    filter_upwards [c.lands, ht.eventually hf] with t hl he
    exact he.mpr ⟨hl, rfl⟩
  recover := by
    have ht : Tendsto (fun y : Vec (n + 1) => Fin.tail y) (𝓝 (Fin.cons z x)) (𝓝 x) :=
      (analyticAt_tail (Fin.cons z x)).continuousAt
    have hp : Tendsto (fun y : Vec (n + 1) => (y 0, Fin.tail y)) (𝓝 (Fin.cons z x)) (𝓝 (z, x)) :=
      ((continuous_apply 0).continuousAt.prodMk (analyticAt_tail (Fin.cons z x)).continuousAt)
    filter_upwards [ht.eventually c.recover, hp.eventually hf] with y hy he hs
    rw [← Fin.cons_self_tail y] at hs
    obtain ⟨hl, hr⟩ := he.mp hs
    change Fin.cons (f (c.g (Fin.tail y ∘ c.idx - x ∘ c.idx)))
      (c.g (Fin.tail y ∘ c.idx - x ∘ c.idx)) = y
    rw [hy hl, ← hr, Fin.cons_self_tail]

end LocalChart
end ZilberPink.Coordinates
