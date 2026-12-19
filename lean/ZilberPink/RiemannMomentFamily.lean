import ZilberPink.RiemannMomentBranch
import ZilberPink.ParameterLocalRoot

/-!
# Local homeomorphism on any continuous space of valid moment data
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Moments
open Coordinates
variable {n d m : ℕ}

open Topology
variable {Y : Type} [TopologicalSpace Y]

structure Family (Y : Type) [TopologicalSpace Y] (d n m : ℕ) where
  u : C(Y,Data n m)
  valid : ∀ y, Valid d (u y)

namespace Family
variable (L : Family Y d n m)

def set : Set (Y × Vec n) := {x | Satisfies (L.u x.1).1 (L.u x.1).2 x.2}
abbrev Total := ↥L.set
def proj (x : L.Total) := x.val.1
def v (x : L.Total) := x.val.2
theorem cont : Continuous L.proj := continuous_fst.comp continuous_subtype_val

theorem local_graph (x : L.Total) :
    ∃ G : Data n m → Vec n, AnalyticAt ℂ G (L.u (L.proj x)) ∧ G (L.u (L.proj x)) = L.v x ∧
      ∀ᶠ y in 𝓝 x.val, y ∈ L.set ↔ y.2 = G (L.u y.1) := by
  obtain ⟨G,hg,he,h⟩ := (L.valid x.val.1).branch x.property
  refine ⟨G,hg,he,?_⟩
  have hc : Continuous (fun y : Y × Vec n => (L.u y.1,y.2)) :=
    (L.u.continuous.comp continuous_fst).prodMk continuous_snd
  exact ((hc.tendsto x.val).eventually h).mono fun y hy => hy (L.valid y.1)

theorem local_coords (x : L.Total) :
    ∃ G : Data n m → Vec n, AnalyticAt ℂ G (L.u (L.proj x)) ∧
      ∀ᶠ y in 𝓝 x, L.v y = G (L.u (L.proj y)) := by
  obtain ⟨g,h,_,k⟩ := L.local_graph x
  exact ⟨g,h,((continuous_subtype_val.tendsto x).eventually k).mono fun y hy => hy.mp y.property⟩

theorem open_map : IsOpenMap L.proj := by
  intro A hA
  rw [isOpen_iff_mem_nhds]
  rintro _ ⟨b,hb,rfl⟩
  obtain ⟨U,ho,he⟩ := isOpen_induced_iff.mp hA
  obtain ⟨g,h,hg,k⟩ := L.local_graph b
  let f := fun y : Y => (y,g (L.u y))
  have hf : ContinuousAt f (L.proj b) :=
    continuousAt_id.prodMk (h.continuousAt.comp L.u.continuous.continuousAt)
  have heq : f (L.proj b) = b.val := Prod.ext rfl hg
  have hU : b.val ∈ U := by rwa [← he] at hb
  have ht := hf.tendsto
  rw [heq] at ht
  filter_upwards [ht.eventually k,ht.eventually (ho.eventually_mem hU)] with y hy hyU
  exact ⟨⟨f y,hy.mpr rfl⟩,he ▸ hyU,rfl⟩

theorem local_homeomorph : IsLocalHomeomorph L.proj := by
  apply isLocalHomeomorph_iff_isOpenEmbedding_restrict.mpr
  intro b
  obtain ⟨g,_,hg⟩ := L.local_coords b
  obtain ⟨A,hA,ho,hb⟩ := mem_nhds_iff.mp hg
  refine ⟨A,ho.mem_nhds hb,isOpenEmbedding_iff_continuous_injective_isOpenMap.mpr
    ⟨L.cont.comp continuous_subtype_val,?_,L.open_map.comp ho.isOpenMap_subtype_val⟩⟩
  intro u v he
  exact Subtype.ext (Subtype.ext (Prod.ext he
    ((hA u.property).trans ((congrArg (g ∘ L.u) he).trans (hA v.property).symm))))

end Family

end Moments

end
end ZilberPink.RiemannCover
