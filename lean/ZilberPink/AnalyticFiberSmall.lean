import ZilberPink.AnalyticFiberRank
import ZilberPink.AnalyticFiberCritical

/-!
# Analytic dimension bound for parameters with nonmeagre sections
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Metric Module
namespace LowerDimension
variable {k n d : ℕ} {A : Set (Vec k)} {U : Set (Vec n)} {F : Vec n → Vec k}

def thickSections (T : Set (Vec (k+d))) : Set (Vec k) :=
  {a | ¬ IsMeagre {x : Vec d | Fin.append a x ∈ T}}

theorem Small.thickSections {T : Set (Vec (k+d))} (h : Small (k+d) T) :
    Small k (thickSections (d:=d) T) := by
  induction h with
  | @image n U f hn hf =>
    let V := {x | AnalyticAt ℂ f x}
    have ho : IsOpen V := isOpen_iff_mem_nhds.mpr fun _ hx => hx.eventually_analyticAt
    let F := fun t => f t ∘ Fin.castAdd d
    let G := fun t => f t ∘ Fin.natAdd k
    have hF : AnalyticOnNhd ℂ F V := fun x hx =>
      analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp hx (i.castAdd d)
    have hG : AnalyticOnNhd ℂ G V := fun x hx =>
      analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp hx (Fin.natAdd k i)
    apply (small_critical ho hF).subset
    intro a ha
    apply critical_of_section hn ho hF hG
    intro hm
    apply ha
    apply hm.mono
    rintro t ⟨x,hx,he⟩
    refine ⟨x,⟨hf x hx,?_⟩,?_⟩
    · exact funext fun i => (congrFun he (i.castAdd d)).trans (Fin.append_left ..)
    · exact funext fun i => (congrFun he (Fin.natAdd k i)).trans (Fin.append_right ..)
  | subset _ hs ih =>
    exact ih.subset (fun _ ha hm => ha (hm.mono fun _ h => hs h))
  | @union I _ B _ ih =>
    apply (Small.union ih).subset
    intro a ha
    by_contra hn
    have hB (i : I) : IsMeagre {x : Vec d | Fin.append a x ∈ B i} :=
      Classical.byContradiction fun hh => hn (mem_iUnion_of_mem i hh)
    apply ha
    apply (isMeagre_iUnion hB).mono
    intro x hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion_of_mem i hi

end LowerDimension
end
end ZilberPink.Coordinates
