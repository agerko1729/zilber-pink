import ZilberPink.StrataTubeFixed
import ZilberPink.ABXCuts
import ZilberPink.FrameSpecialization
import ZilberPink.PeriodExcessBound

/-!
# Bounding the dimension of the parameter model by coordinates isolating the puncture tuple
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Energy.Characters AffineLine TubeModel

open Fuchsian.Infinitesimal.Equations Fuchsian.Infinitesimal.Equations.Filtered.Exceptional
open LowerDimension
namespace TubeModel

variable {k n l q d : ℕ} {P : Finset ℂ} {w : ℂ} (D : Envelope P w)

def Isolates (u : Vec n) (c : Fin d → Fin n) : Prop :=
  ∀ᶠ v in 𝓝 u, Specialization.Specializes u v → v ∘ c = u ∘ c → v = u

theorem isolates_chart {u : Vec n} (C : Specialization.Chart u d) : Isolates u C.idx := by
  filter_upwards [C.recover] with v hv hs he
  rw [he,sub_self,C.center] at hv
  exact (hv hs).symm

theorem Envelope.dimension_of_isolates {c : Fin d → Fin P.card}
    (hf : Injective (fun t => D.T.M.chart D.j t ∘ D.s))
    (he : D.T.M.chart D.j (D.T.M.value D.b) ∘ D.s = numbered P)
    (hc : Isolates (numbered P) c) : (Order.height (whole D.T.X)).toNat ≤ d := by
  let b := D.T.M.value D.b
  let M := D.T.M
  let u := (PeriodExcess.select D.s) ∘ M.chart D.j
  have ha : M.GermAnalytic u b := (M.germAnalytic_chart (D.hj b)).comp ((PeriodExcess.select D.s).analyticAt _)
  have hb : u b = numbered P := he
  have ht : M.Near b (fun z => u z ∘ c = u b ∘ c → z = b) := by
    apply (M.eventually_point_iff b (fun z => u (M.value z) ∘ c = u b ∘ c → M.value z = b)).mp
    unfold Isolates at hc
    rw [← hb] at hc
    have h := ha.continuousAt.tendsto
    simp only [comp_apply,M.value_point] at h
    filter_upwards [h.eventually hc] with z hz he
    have hz' := specializes_proj D.s (D.specializes (M.value z))
    change Specialization.Specializes (u b) (u (M.value z)) at hz'
    exact hf (hz hz' he)
  let F := (PeriodExcess.select c) ∘ u
  have hF : M.GermAnalytic F b := ha.comp ((PeriodExcess.select c).analyticAt _)
  let Q := fun _ : D.T.X => (0 : Vec 0)
  have hQ : M.GermAnalytic Q b := ha.comp (analyticAt_const (v := (0 : Vec 0)))
  have h := ProjectiveModel.sdim_le_of_isolated_cut (Y := whole D.T.X) (mem_univ b) hF hQ
    (ht.mono fun _ hu _ he _ => hu he)
  unfold sdim at h
  omega

end TubeModel
end
end ZilberPink.Coordinates
