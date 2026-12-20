import ZilberPink.TubeModelPersistent
import ZilberPink.LowFamilyLifting

/-!
# Persistence at a limit of nonexceptional realizations in one marking
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates PathCover Fuchsian Fuchsian.Infinitesimal

namespace Family

variable {B : Type} [TopologicalSpace B] {q r : ℕ} (D : Family B q) {x y : B}

open TubeModel Configuration Equations.Filtered Equations.Filtered.Exceptional
namespace VerticalLift
variable {T : ModelObj} {ht : T.M.StableOverAlgebraics} {v : Fin q → RelativeLine.Site ht}
    {F : Family T.M.Points q} {y : T.M.Points} {V : Variation (AffineLine.model (F.X y).P) r}
    {E : V.MonodromySplit (AffineLine.smooth _) (ClosedFamily.mark (F.X y).w)}
    (L : F.VerticalLift y V E) (h : Presents v F)
    {j : Fin T.n} {s : Fin q → Fin T.n} (hj : ∀ z, T.M.rep z j ≠ 0)
    (hp : ∀ z, deleted s (T.M.chart j z) = (F.X (T.M.point z)).P)

open Equations
variable (hm : F.stationary) (hx : F.arithmeticMark) {S : Set (F.Loop y)} (hs : S.Finite) (hg : Generates S)

include ht hj hp hm hx hs hg

theorem persistent_of_approach
    (he : ∃ᶠ b in 𝓝 y, Carries E.moving.variation (F.X y).w S (F.X b).P ∧
      b ∉ exceptionalParameters T j) : Persistent (E := E) := by
  have ha : F.regularPoles := model_atlas ht T.smooth.2 hj hp
  refine ⟨hm,hx,ha,?_⟩
  let b := F.hodgeSheet y E.moving.variation
  let A := F.possible 0 E.moving.variation.label (form (E := E))
  have hv : F.represents b 0 E.moving.variation.label (form (E := E)) E.moving.variation :=
    ⟨E.moving.weighted.weight,rfl,rfl,fun _ => rfl⟩
  have hc : IsClosed (interior A) := (F.interior_possible hm hx ha).1
  apply hc.closure_subset
  apply mem_closure_iff_nhds.mpr
  intro U hU
  have hu := (F.sheets (Mat E.s)).covering.isOpenMap.image_mem_nhds (inter_mem hU (F.near_possible_iff hm hs hg hv))
  obtain ⟨t,⟨hr,ht'⟩,c,⟨h₁,h₂⟩,rfl⟩ := (he.and_eventually hu).exists
  obtain ⟨P,hP,_,_⟩ := model_patch ht T.smooth.2 hj (P := fun z => (F.X z).P) hp (T.M.value c.proj)
  exact ⟨c,h₁,F.interior_off_low hm hx (h₂.mpr hr) P (by rw [hP];exact ht')⟩

variable {u : Vec T.n} {O : Set (Vec T.n)} (hu : T.M.chart j (T.M.value y) = u)
include hu

theorem persistent_of_locus
    (he : ∃ᶠ b in 𝓝 u, b ∈ markedLocus E.moving.variation (F.X y).w S s u O ∧
      b ∉ lowTuples T.n (Order.height (whole T.X)).toNat) : Persistent (E := E) := by
  apply persistent_of_approach (ht := ht) hj hp hm hx hs hg
  intro hn
  obtain ⟨W,hW,h₁⟩ := ((T.M.eventually_point_iff (T.M.value y) _).mp hn).in_chart (hj _)
  have hl := ht.eventually_chart_of_specializes T.M.definedOverAlgebraics_univ (mem_univ (T.M.value y)) (hj _)
  rw [hu] at hW hl
  obtain ⟨b,⟨ha,hb⟩,hw,hy⟩ := (he.and_eventually (inter_mem hW hl)).exists
  obtain ⟨t,_,ht',rfl⟩ := hy (mem_parameterClosure.mp ha.2.1)
  exact h₁ t ht' hw ⟨(hp t) ▸ ha.2.2,hb⟩

theorem persistent_of_curve (hd : (Order.height (whole T.X)).toNat ≤ 1)
    (he : UncountableGerm (markedLocus E.moving.variation (F.X y).w S s u O) u) : Persistent (E := E) :=
  persistent_of_locus (ht := ht) hj hp hm hx hs hg hu (he.avoids ((small_lowTuples _).countable hd))

end VerticalLift

end Family
end
end ZilberPink.Energy.Characters
