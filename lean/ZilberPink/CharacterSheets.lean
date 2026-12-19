import Mathlib.Topology.Covering.Basic

/-!
# A covering from local identifications with discrete fibers
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

variable (B : Type*) [TopologicalSpace B] (L : B → Type*)

/-- Fiber identifications on open neighborhoods of each point.
Changes of identification on overlap are locally constant. -/
structure Sheets where
  patch : B → Set B
  mem : ∀ x, x ∈ patch x
  opened : ∀ x, IsOpen (patch x)
  tr : ∀ x y, y ∈ patch x → L x ≃ L y
  self : ∀ x a, tr x x (mem x) a = a
  agree : ∀ x y (hy : y ∈ patch x), ∀ᶠ z in 𝓝 y, ∀ (h : z ∈ patch x) (k : z ∈ patch y) a,
    tr x z h a = tr y z k (tr x y hy a)

namespace Sheets
variable {B : Type*} [TopologicalSpace B] {L : B → Type*} (D : Sheets B L)

/-- The topology of the total space depends on the identifications. -/
structure Total (D : Sheets B L) where
  proj : B
  label : L proj

def point (x : B) (a : L x) (y : B) (hy : y ∈ D.patch x) : D.Total := ⟨y,D.tr x y hy a⟩

def neighborhood (S : Set D.Total) (u : D.Total) : Prop :=
  ∀ᶠ y in 𝓝 u.proj, ∀ h : y ∈ D.patch u.proj, D.point u.proj u.label y h ∈ S

instance : TopologicalSpace D.Total where
  IsOpen S := ∀ u ∈ S, D.neighborhood S u
  isOpen_univ := fun _ _ => .of_forall fun _ _ => mem_univ _
  isOpen_inter := fun _ _ hs ht u hu =>
    ((hs u hu.1).and (ht u hu.2)).mono fun _ h k => ⟨h.1 k,h.2 k⟩
  isOpen_sUnion := by
    intro S h u hu
    obtain ⟨T,hT,ht⟩ := hu
    exact (h T hT u ht).mono fun _ he k => ⟨T,hT,he k⟩

theorem continuous_proj : Continuous (Total.proj : D.Total → B) :=
  continuous_def.mpr fun _ h _ hu => (h.eventually_mem hu).mono fun _ hv _ => hv

def sectionAt (x : B) (a : L x) (y : D.patch x) := D.point x a y y.2

theorem continuous_sectionAt (x : B) (a : L x) : Continuous (D.sectionAt x a) := by
  refine continuous_def.mpr fun S hS => isOpen_iff_mem_nhds.mpr fun y hy => ?_
  have he := hS (D.sectionAt x a y) hy
  have hh := ((D.agree x y y.2).and ((D.opened y).eventually_mem (D.mem y))).and he
  filter_upwards [(continuous_subtype_val.tendsto y).eventually hh] with z hz
  change D.point x a z z.2 ∈ S
  have ht : D.point y (D.tr x y y.2 a) z hz.1.2 ∈ S := hz.2 _
  simpa only [point,hz.1.1 z.2 hz.1.2 a] using ht

end Sheets

end
end ZilberPink.Energy.Characters
