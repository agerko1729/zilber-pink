import ZilberPink.RiemannMomentCover
import ZilberPink.RiemannMomentGrowth
import ZilberPink.RiemannModelSeparate

/-!
# Using the recovered coordinates on a topologically equivalent cover
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Moments
open Coordinates
variable {n d m : ℕ}

variable {P : Finset ℂ} (a : Base d n m P)

variable {Ω : Type} [TopologicalSpace Ω] {π : Ω → punctured P} (S : Sheets π)
    (e : Ω ≃ₜ (plane a).Total) (he : ∀ x, (plane a).proj (e x) = π x)

include he in
theorem controlled (k : Fin n) : S.Controlled (fun x => (plane a).v (e x) k) := by
  constructor
  · intro x
    let L := S.A.chart x
    have hL : (π x).val ∈ L.domain := L.project (S.A.mem x)
    have hx : L.lift (π x).val = x := L.recover (S.A.mem x)
    obtain ⟨G,hg,h⟩ := (plane a).local_coords (e x)
    rw [he] at hg
    have ha : AnalyticAt ℂ (fun u : ℂ => G (a.val,u) k) (π x).val :=
      (analyticAt_pi_iff.mp hg k).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    apply ha.congr
    have ht : Tendsto (e ∘ L.lift) (𝓝 (π x).val) (𝓝 (e x)) := by
      simpa only [Function.comp_apply,hx] using (e.continuous.comp L.cont).tendsto (π x).val
    filter_upwards [ht.eventually h,L.open_domain.eventually_mem hL] with u hu h'
    change (plane a).v (e (L.lift u)) = G (a.val,((plane a).proj (e (L.lift u))).val) at hu
    have hv : (π (L.lift u)).val = u := L.proj _ h'
    rw [he,hv] at hu
    exact (congrFun hu k).symm
  refine monic_grows (monic a.property k) fun y => ?_
  rw [eval_poly]
  have hh := ((e y).property k).1
  change value a.val (k,none) ((plane a).proj (e y)).val _ = 0 at hh
  rwa [he] at hh

def coordinates : S.CoordinatesOn n where
  v x := (plane a).v (e x)
  controlled := controlled a S e he
  separates x y h hv := e.injective (Subtype.ext (Prod.ext ((he x).trans (h.trans (he y).symm)) hv))

end Moments

end
end ZilberPink.RiemannCover
