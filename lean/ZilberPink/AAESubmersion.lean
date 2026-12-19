import ZilberPink.AAEJacobian
import ZilberPink.AAERank

/-!
# Local rank of a projection at samples of the exact locus
-/

namespace ZilberPink.Precision.Locus

open Filter Separation Coordinates MvPolynomial Module
open scoped Topology

variable {n m : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {z : ℕ → Vec m}
    (G : MaximalSystem L u z) (i : Fin n → Fin m)

theorem MaximalSystem.projected_rank (hu : Tendsto u (L : Filter ℕ) atTop) :
    ∀ᶠ a in (L : Filter ℕ), ∀ᶠ t in 𝓝 0,
      finrank ℂ (fderiv ℂ (selectMap i ∘ (G.chart a).c) t).toLinearMap.range =
      finrank ℂ (fderiv ℂ (selectMap i ∘ (G.chart a).c) 0).toLinearMap.range := by
  let A := fun a => projectedFields i G.s (G.p a)
  have hA (jk : Fin n × Fin m) : LowHeight L u (fun a => A a jk.1 jk.2) := by
    by_cases h : jk.2 ∈ G.s
    · simpa only [A,projectedFields,tangentFields,if_pos h,Pi.zero_apply] using lowHeight_zero (I := Fin m) hu
    simpa only [A,projectedFields,tangentFields,if_neg h] using G.low_fields hu _ _
  obtain ⟨b,hb,hp⟩ := exists_common_budget hu hA
  filter_upwards [hp,G.all_tests hu (subpower_projectionCost (n := m) hu (hb.add hu (subpower_const hu n))),
    G.system.zero,G.lands] with a hp ht hz hl
  obtain ⟨K,hK,D,hr,hD,hd,hp⟩ := hp
  letI := hK
  have hb : b a ≤ b a+n := Nat.le_add_right ..
  have hh := eventually_rank_of_tests (hr.trans hb) hD (hd.trans (Nat.pow_le_pow_right (by decide) hb)) ht
    (A a) (by rw [Fintype.card_fin]; omega)
    (fun j k => ⟨(hp (j,k)).1.trans hb,(hp (j,k)).2.mono hb⟩)
  let C := G.chart a
  have ht : Tendsto C.c (𝓝 0) (𝓝 (z a)) := by simpa only [C.center] using C.analytic.continuousAt.tendsto
  have h := C.projected_range i
  filter_upwards [h,ht.eventually hh,ht.eventually (C.locus_iff hz),hl] with t hv hh hP hl
  rw [hv,h.self_of_nhds,C.center]
  exact hh (hP.mpr ((G.equations_iff a _).mp hl))

end ZilberPink.Precision.Locus
