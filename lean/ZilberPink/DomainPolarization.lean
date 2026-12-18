import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import ZilberPink.HodgeDomainRegular
import ZilberPink.IntegralSimilitude
import ZilberPink.PolarizationSum

/-!
# A rational polarization invariant under the domain action

Domain preservation forces an integral element of the generic
group to preserve the original form. Summing over representatives
of the finite coset space gives a polarization invariant under
the entire group. It works simultaneously at all domain splittings.
-/

namespace ZilberPink.Coordinates

open Set DomainQuotient

variable {r : ℕ} {Γ H : Subgroup (RationalChange r)} {w : ℤ} {a : Fin r → ℤ}
    {S : Set (Mat r)} {Q : Matrix (Fin r) (Fin r) ℚ}

private theorem exists_coset_polarization (hS : ∀ B ∈ S, Polarized w a Q B)
    (hD : ∀ e ∈ Γ, ∀ B ∈ S, e.l * B ∈ S) (hi : H.relIndex Γ ≠ 0)
    (hH : ∀ e ∈ Γ, e ∈ H → ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u) :
    ∃ P, (∀ B ∈ S, Polarized w a P B) ∧
      ∀ e ∈ Γ, ∀ v u, pairing P (e.l.mulVec v) (e.l.mulVec u) = pairing P v u := by
  classical
  letI : (H.subgroupOf Γ).FiniteIndex := ⟨hi⟩
  let J := Γ ⧸ H.subgroupOf Γ
  letI := Fintype.ofFinite J
  let f := fun j : J => j.out.val
  let P := fun j => (f j).pushPairing Q
  have hm (t : Γ) (j : J) : (f (t • j))⁻¹ * t.val * f j ∈ H := by
    change (t • j).out⁻¹ * t * j.out ∈ H.subgroupOf Γ
    rw [mul_assoc, ← QuotientGroup.eq, QuotientGroup.out_eq', ← smul_eq_mul, MulAction.Quotient.mk_smul_out]
  have he (t : Γ) (j : J) (v u : Vec r) :
      pairing (P (t • j)) (t.val.l.mulVec v) (t.val.l.mulVec u) = pairing (P j) v u := by
    let b := (f (t • j))⁻¹ * t.val * f j
    have hb : b ∈ Γ := Γ.mul_mem (Γ.mul_mem (Γ.inv_mem (t • j).out.property) t.property) j.out.property
    have ha (x : Vec r) : b.l.mulVec ((f j).v.mulVec x) = (f (t • j)).v.mulVec (t.val.l.mulVec x) := by
      simp only [b, RationalChange.mul_l, RationalChange.inv_l, Matrix.mulVec_mulVec,
        mul_assoc, RationalChange.lv, mul_one]
    simp only [P, RationalChange.pairing_pushPairing, ← ha]
    exact hH b hb (hm t j) _ _
  refine ⟨∑ j, P j, ?_, ?_⟩
  · intro B hB
    refine Polarized.sum Finset.univ P Finset.univ_nonempty fun j _ => ?_
    have h := (f j).polarized_pushPairing (hS _ (hD _ (Γ.inv_mem j.out.property) B hB))
    change Polarized w a (P j) ((f j).l * ((f j).v * B)) at h
    rwa [← mul_assoc, RationalChange.lv, one_mul] at h
  · intro e he' v u
    let t : Γ := ⟨e, he'⟩
    rw [pairing_sum, pairing_sum]
    calc
      _ = ∑ j : J, pairing (P (t • j)) (e.l.mulVec v) (e.l.mulVec u) :=
        (Equiv.sum_comp (MulAction.toPerm t) (fun j : J => pairing (P j) (e.l.mulVec v) (e.l.mulVec u))).symm
      _ = _ := Finset.sum_congr rfl fun j _ => he t j v u

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (z : X)
    (hD : ∀ e ∈ Γ, ∀ B ∈ frames (V.hodgeDomain z), e.l * B ∈ frames (V.hodgeDomain z))

include hs hD in
/-- A rational action preserving the orbit of generic flags
also preserves the generic group under conjugation. -/
theorem normalizes_of_preserves_domain :
    ∀ e ∈ Γ, MapsTo e.act (V.genericGroup z) (V.genericGroup z) := by
  intro e he
  letI := M.pathConnected_points
  obtain ⟨x, _, hm⟩ := (V.group_isGreatest (whole X)).1
  let γ := PathConnectedSpace.somePath (M.point x) (M.point z)
  let B := (V.transportedFrame γ).val
  have hB := V.polarized_transportedFrame γ
  have hb : B ∈ frames (V.hodgeDomain z) := ⟨_, V.transportedFrame_mem_hodgeDomain hs γ, rfl⟩
  obtain ⟨C, hc, hec⟩ := hD e he B hb
  have hG := V.rational_genericGroup hs z
  obtain ⟨T, ht, hf, hg⟩ := hG.genericDomain_subset_containmentLocus
    (V.polarized z z (V.covers z)) (V.torus_subset_genericGroup z) hc
  have h' : ∀ p, step V.label (e.l * B) p = step V.label T p := by rwa [hec] at hf
  have hp := (e.polarized_pushPairing hB).piece_eq_of_step_eq ht h'
  have heq : V.genericGroup z = pointGroup V.weight V.label B :=
    (V.genericGroup_eq_transport hs hm γ).trans
      ((V.transportChange γ).pointGroup_eq (fun _ => (columnSpace_mul _ _ _).symm))
  have heq' : e.act '' V.genericGroup z = pointGroup V.weight V.label T := by
    rw [heq]
    exact e.pointGroup_eq fun p => (columnSpace_mul _ _ _).symm.trans (hp p)
  intro g h
  exact (heq'.le.trans (pointGroup_le _ _ _ hG hg)) ⟨g, h, rfl⟩

include hs hD in
/-- A subgroup of integral elements of the generic group
suffices when its relative index in the acting group is finite. -/
theorem exists_invariant_polarization (hH : ∀ e ∈ H, e.l ∈ V.genericGroup z ∧ e.integral)
    (hi : H.relIndex Γ ≠ 0) :
    ∃ P, (∀ B ∈ frames (V.hodgeDomain z), Polarized V.weight V.label (V.Q z) B →
      Polarized V.weight V.label P B) ∧
      ∀ e ∈ Γ, ∀ v u, pairing P (e.l.mulVec v) (e.l.mulVec u) = pairing P v u := by
  let S := {B ∈ frames (V.hodgeDomain z) | Polarized V.weight V.label (V.Q z) B}
  have ha : ∀ e ∈ Γ, ∀ B ∈ S, e.l * B ∈ S := by
    rintro e he B ⟨hB, hp⟩
    have hm := hD e he B hB
    refine ⟨hm, (e.polarized_pushPairing hp).of_mem_polarizedFrames ?_⟩
    obtain ⟨C, _, hc⟩ := hm
    exact hc ▸ C.property
  have hz : V.H z z ∈ S := by
    have hB := V.polarized z z (V.covers z)
    exact ⟨⟨⟨_, hB.mem_polarizedFrames⟩, (V.rational_genericGroup hs z).mem_real_orbit_self hB.basis, rfl⟩, hB⟩
  have hh (e : RationalChange r) (he : e ∈ Γ) (he' : e ∈ H) :
      ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u :=
    e.isometry_of_integral_similitude (hH e he').2 (V.genericGroup_le_similitudeGroup hs z (hH e he').1)
      hz.2 (ha e he _ hz).2
  obtain ⟨P, hp, hP⟩ := exists_coset_polarization (S := S) (fun _ h => h.2) ha hi hh
  exact ⟨P, fun B hB hpol => hp B ⟨hB, hpol⟩, hP⟩

end Variation

end ZilberPink.Coordinates
