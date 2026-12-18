import ZilberPink.StabilizerTransport
import ZilberPink.PeriodStabilizerCount
import ZilberPink.HodgeIdentification

/-!
# Local constancy on strata of equal stabilizer order

On the domain quotient, regularity in each dimension is locally
constant along each stratum of fixed stabilizer order. If the
closure of the period image fills the quotient, this gives local
constancy of the singularity test on the corresponding strata
of the base.
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter PolarizedQuotient DomainQuotient
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) (hs : M.Smooth) {z : X} {Γ : Subgroup (RationalChange r)}
  (hΓ : V.monodromyGroup z ≤ Γ)
  (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
  (hI : ∀ e ∈ Γ, e.integral)
  (hN : ∀ e ∈ Γ, MapsTo e.act (V.genericGroup z) (V.genericGroup z))

include hs hQ hI hN

theorem eventually_regular_univ_iff_of_count (p : DomainQuotient Γ (V.hodgeDomain z)) :
    ∀ᶠ q in 𝓝 p, stabilizerCount q.val = stabilizerCount p.val →
      ∀ k, Regular univ q k ↔ Regular univ p k := by
  obtain ⟨B, rfl⟩ := surjective_project p
  have h := V.eventually_regular_univ_iff_of_stabilizer_eq hs hQ hI hN B
  have hl := (continuous_subtype_val.tendsto B).eventually (eventually_flagStabilizer_le hQ hI B.val)
  have hf : (flagStabilizer Γ B.val : Set (RationalChange r)).Finite := finite_flagStabilizer hQ hI B.val
  have ho := V.isOpenQuotientMap_hodgeDomain hQ hN hs
  filter_upwards [ho.isOpenMap.image_mem_nhds (hl.and h)] with q hq hc k
  obtain ⟨C, ⟨hCB, he⟩, rfl⟩ := hq
  change Nat.card (flagStabilizer Γ C.val) = Nat.card (flagStabilizer Γ B.val) at hc
  have hBC : flagStabilizer Γ B.val ≤ flagStabilizer Γ C.val :=
    (eq_of_subset_of_ncard_le hCB hc.ge hf).ge
  exact (he (le_antisymm hBC hCB) k).symm

theorem near_hodgeSingular_of_count (hd : closure (V.domainPeriodImage hΓ (V.hodgeDomain z) (whole X)) = univ)
    (x : X) :
    M.Near x (fun y => V.periodStabilizerCount hΓ y = V.periodStabilizerCount hΓ x →
      (V.chosenPeriodMap hΓ y ∈ V.hodgeSingular hΓ ↔ V.chosenPeriodMap hΓ x ∈ V.hodgeSingular hΓ)) := by
  let P := V.hodgePeriodMap hΓ hs
  have he := V.eventually_regular_univ_iff_of_count hs hQ hI hN (P (M.point x))
  have h := (V.continuous_hodgePeriodMap hΓ hs).continuousAt.eventually he
  refine ((M.eventually_point_iff x _).mp h).mono fun y hy hc => ?_
  rw [V.mem_hodgeSingular_iff hΓ hs, V.mem_hodgeSingular_iff hΓ hs, hd]
  exact not_congr (exists_congr (hy hc))

end ZilberPink.Coordinates.Variation
