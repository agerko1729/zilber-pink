import ZilberPink.YHChart
import ZilberPink.YHChain

/-!
# Matching the local metric charts along a lifted path
-/

namespace ZilberPink.Energy.Hermitian.FlatMetric.Fits

open Set Matrix Metric

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    {X : FlatCover F Ω} {ρ : F →* Mat r} {M : FlatMetric X ρ}
    {D E : Disk} {L : DiskLift X.proj D} {K : DiskLift X.proj E}
    {P Q : Chart r} (hp : M.Fits L P) (hq : M.Fits K Q)

include hp hq

theorem next (hd : D.Next E) (ha : EqOn L.lift K.lift (D.region ∩ E.region)) : P.Next Q := by
  unfold Chart.Next
  rw [hp.disk, hq.disk]
  refine ⟨hd, fun z hz => ?_⟩
  have h := hd.lens_subset hz
  rw [hp.values z h.1, hq.values z h.2, ha h]

theorem starts (hd : E = D) (he : K.lift E.center = L.lift D.center) : P.Closes Q 1 := by
  subst E
  have hm : D.center ∈ D.region := mem_closedBall_self D.pos.le
  have ha := K.agree L X.cover ⟨hm, hm⟩ he
  refine ⟨hq.disk.trans hp.disk.symm, fun z hz => ?_⟩
  rw [hp.disk] at hz
  rw [hq.values z hz, hp.values z hz, ha ⟨hz, hz⟩, conjTranspose_one, one_mul, mul_one]

theorem closes (hd : E = D) {a : F} (he : K.lift E.center = X.deck a (L.lift D.center)) :
    P.Closes Q (ρ a) := by
  subst E
  have hm : D.center ∈ D.region := mem_closedBall_self D.pos.le
  have ha := K.agree (X.translate L a) X.cover ⟨hm, hm⟩ he
  refine ⟨hq.disk.trans hp.disk.symm, fun z hz => ?_⟩
  rw [hp.disk] at hz
  rw [hq.values z hz, hp.values z hz, ha ⟨hz, hz⟩]
  exact M.equivariant a _

end ZilberPink.Energy.Hermitian.FlatMetric.Fits
