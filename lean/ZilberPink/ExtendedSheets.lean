import ZilberPink.ContinuousSheets
import ZilberPink.ProjectedSheets

/-!
# Fibers ordered with holomorphic mixed moments

The ordering need not be continuous on an open neighborhood.
At each parameter a new ordering can be chosen continuous at
that point, without changing any moment.
-/

namespace ZilberPink.Coordinates

open Set Filter ComplexGerms
open scoped Topology

variable {n k : ℕ}

/-- A projection with finite local fibers and multiplicities
that make all power sums holomorphic. -/
structure ExtendedSheets (S : Set (Vec n)) (x : Vec n) (π : Vec n →L[ℂ] Vec k) where
  U : Set (Vec k)
  V : Set (Vec n)
  open_U : IsOpen U
  convex_U : Convex ℝ U
  center_U : π x ∈ U
  open_V : IsOpen V
  center_V : x ∈ V
  bounded_V : Bornology.IsBounded V
  compact : IsCompact (S ∩ closure V)
  no_boundary : ∀ y ∈ S ∩ closure V, π y ∈ U → y ∈ V
  isolates : ∀ y ∈ S ∩ V, π y = π x → y = x
  N : ℕ
  G : Fin N → Vec k → Vec n
  covers : ∀ u ∈ U, {y ∈ S ∩ V | π y = u} = range (fun i => G i u)
  analytic_moments : ∀ b : Fin n → ℕ, AnalyticOnNhd ℂ (fun u => ∑ i, ∏ j, G i u j ^ b j) U
  frequently_injective : ∀ u ∈ U, ∃ᶠ t in 𝓝 u, Function.Injective (fun i => G i t)

namespace ExtendedSheets

variable {S : Set (Vec n)} {x : Vec n} {π : Vec n →L[ℂ] Vec k} (L : ExtendedSheets S x π)

theorem mem_fiber {u : Vec k} (hu : u ∈ L.U) (i : Fin L.N) :
    L.G i u ∈ S ∩ L.V ∧ π (L.G i u) = u := by
  change L.G i u ∈ {y ∈ S ∩ L.V | π y = u}
  rw [L.covers u hu]
  exact mem_range_self i

theorem exists_reordering (u : Vec k) (hu : u ∈ L.U) :
    ∃ e : Vec k → Equiv.Perm (Fin L.N), e u = 1 ∧ ∀ i, ContinuousAt (fun t => L.G (e t i) t) u := by
  let K := {v : Fin L.N → Vec n | ∀ i, v i ∈ S ∩ closure L.V}
  have hc : IsCompact K := isCompact_pi_infinite fun _ => L.compact
  apply exists_reordering_of_moments (G := fun t i => L.G i t) hc
  · filter_upwards [L.open_U.mem_nhds hu] with t ht i
    exact ⟨(L.mem_fiber ht i).1.1, subset_closure (L.mem_fiber ht i).1.2⟩
  · exact continuousAt_pi.mpr fun b => (L.analytic_moments b u hu).continuousAt

end ExtendedSheets
end ZilberPink.Coordinates
