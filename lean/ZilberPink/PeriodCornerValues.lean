import ZilberPink.PeriodCornerCharts
import ZilberPink.PeriodCornerRecover
import Mathlib.Topology.Ultrafilter

/-!
# The limits over a finite family of compact cores form a closed set
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

namespace ProjectiveModel
open ArcResolution ComplexGerms


namespace TorusChart
variable (J : Finset M.TorusChart) {Y : Type} [TopologicalSpace Y] [Nonempty Y] [T2Space Y] (p : X → Y)

def value (P : M.TorusChart) := limit univ (p ∘ P.f)
def usable (P : M.TorusChart) := extended univ (p ∘ P.f)
def core (P : M.TorusChart) := inner P.d ∩ usable p P
def values := ⋃ P ∈ J, value p P '' core p P

variable (h : ∀ P ∈ J, ClusterTest univ (p ∘ P.f))
include h

theorem lift_values {b : Y} {F : Ultrafilter Y} (hf : (F : Filter Y) ≤ 𝓝 b) (hs : values J p ∈ F) :
    ∃ P ∈ J, ∃ t ∈ core p P, value p P t = b ∧ (F : Filter _) ≤ Filter.map (value p P) (𝓝 t) := by
  have hv : ∀ᶠ y in (F : Filter Y), ∃ Q : ↥J, y ∈ value p Q.val '' core p Q.val := by
    filter_upwards [hs] with y hy
    obtain ⟨P,hp,he⟩ := mem_iUnion₂.mp hy
    exact ⟨⟨P,hp⟩,he⟩
  obtain ⟨P,hp⟩ := Ultrafilter.eventually_exists_iff.mp hv
  exact ⟨P.1,P.2,ClusterTest.lift_limit (h _ P.2) hf (compact_inner _) (inner_subset _) hp⟩

theorem closed_values : IsClosed (values J p) := by
  apply isClosed_of_closure_subset
  intro y hy
  obtain ⟨F,hF,ht⟩ := mem_closure_iff_ultrafilter.mp hy
  obtain ⟨P,hp,t,hu,he,_⟩ := lift_values J p h ht hF
  exact mem_iUnion₂.mpr ⟨P,hp,t,hu,he⟩

theorem near_values {b : Y} {T : Set Y}
    (hn : ∀ P ∈ J, ∀ t ∈ core p P, value p P t = b → value p P ⁻¹' T ∈ 𝓝 t) :
    T ∈ 𝓝[values J p] b := by
  by_contra ht
  have hh : b ∈ closure (values J p \ T) := by
    apply mem_closure_iff_frequently.mpr
    intro he
    apply ht
    exact eventually_nhdsWithin_iff.mpr (he.mono fun _ h hv => not_not.mp fun h' => h ⟨hv,h'⟩)
  obtain ⟨F,hF,ht⟩ := mem_closure_iff_ultrafilter.mp hh
  obtain ⟨P,hp,t,hu,he,hm⟩ := lift_values J p h ht (mem_of_superset hF (fun _ h => h.1))
  obtain ⟨_,hh,h'⟩ := Filter.nonempty_of_mem (inter_mem hF (show T ∈ (F : Filter _) from hm (hn _ hp _ hu he)))
  exact hh.2 h'

end TorusChart

end ProjectiveModel
end
end ZilberPink.Coordinates
