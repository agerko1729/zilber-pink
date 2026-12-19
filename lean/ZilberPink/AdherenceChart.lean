import ZilberPink.ABPRegular
import ZilberPink.AnalyticDomainClosure

/-!
# A regular chart retaining vanishing conditions at a reference point
-/

namespace ZilberPink.ComplexGerms

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (S : Set E) (x : E) (U : Set E)

/-- Every analytic subset of the neighborhood containing this parametrized germ
must contain the reference point. The chart may be centered elsewhere. -/
structure AttachedChart where
  k : ℕ
  g : Vec k → E
  q : E → Vec k
  analytic : AnalyticAt ℂ g 0
  inverse : AnalyticAt ℂ q (g 0)
  lands : ∀ᶠ t in 𝓝 0, g t ∈ S ∩ U ∧ q (g t) = t
  covers : ∀ᶠ z in 𝓝 (g 0), z ∈ S → g (q z) = z
  attached : ∀ T : Set E, (∀ y ∈ U, ZerosAt T y) → (∀ᶠ t in 𝓝 0, g t ∈ T) → x ∈ T

namespace AttachedChart
variable {S x U} (L : AttachedChart S x U)

theorem regular : RegularAt S (L.g 0) L.k :=
  ⟨L.g,L.q,L.analytic,L.inverse,rfl,L.lands.mono fun _ h => ⟨h.1.1,h.2⟩,L.covers⟩

def enlarge {V : Set E} (h : U ⊆ V) : AttachedChart S x V where
  k := L.k
  g := L.g
  q := L.q
  analytic := L.analytic
  inverse := L.inverse
  lands := L.lands.mono fun _ H => ⟨⟨H.1.1,h H.1.2⟩,H.2⟩
  covers := L.covers
  attached T H := L.attached T (fun _ hv => H _ (h hv))

theorem propagate {d : ℕ} {V T : Set (Vec d)} (hc : IsPreconnected V) (ha : ∀ y ∈ V, ZerosAt T y)
    {z : Vec d} (hz : z ∈ V) (ht : T ∈ 𝓝 z) : V ⊆ interior T := by
  have h : V ⊆ interior T ∪ (closure (interior T))ᶜ := by
    intro x hx
    by_cases hy : x ∈ closure (interior T)
    · exact Or.inl ((ha x hx).mem_interior_of_closure_interior hy)
    exact Or.inr hy
  exact hc.subset_left_of_subset_union isOpen_interior isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) h ⟨z,hz,mem_interior_iff_mem_nhds.mpr ht⟩

end AttachedChart

end
end ZilberPink.ComplexGerms
