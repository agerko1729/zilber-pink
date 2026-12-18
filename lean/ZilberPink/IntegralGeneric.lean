import ZilberPink.HodgeDomain
import ZilberPink.PolarizedCopies
import Mathlib.GroupTheory.Index

/-!
# Integral points of the generic group

Suppose a subgroup of integral isometries normalizes a rational
group containing the Hodge torus of one polarized splitting.
The orbit of a line detector consists of integral balanced
tensors of fixed self-pairing in that splitting. Its finiteness
bounds the index of the intersection with the rational group.
-/

namespace ZilberPink.Coordinates

open Set Tensor

variable {r : ℕ} {G : Set (Mat r)} {Γ : Subgroup (RationalChange r)}

namespace RationalGroup

/-- Changes preserving the integral lattice whose matrix belongs to G. -/
noncomputable def integralPoints (hG : RationalGroup G) : Subgroup (RationalChange r) where
  carrier := {e | e.integral ∧ e.l ∈ G}
  one_mem' := by
    have h (i j : Fin r) : ∃ t : ℤ, (t : ℂ) = (1 : Mat r) i j := by
      by_cases he : i = j
      · subst i
        exact ⟨1, by simp⟩
      · exact ⟨0, by simp [he]⟩
    exact ⟨⟨h, h⟩, hG.one_mem⟩
  mul_mem' he hf := ⟨RationalChange.integral_comp he.1 hf.1, hG.mul_mem _ he.2 _ hf.2⟩
  inv_mem' {e} he := by
    obtain ⟨T, hT, h, _⟩ := hG.inverse_mem _ he.2
    have heq : e.v = T := by rw [← mul_one e.v, ← h, ← mul_assoc, e.vl, one_mul]
    exact ⟨⟨he.1.2, he.1.1⟩, show e.v ∈ G from heq.symm ▸ hT⟩

@[simp] theorem mem_integralPoints (hG : RationalGroup G) (e : RationalChange r) :
    e ∈ hG.integralPoints ↔ e.integral ∧ e.l ∈ G := Iff.rfl

variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r}

theorem finite_detector_orbit (hG : RationalGroup G) (hB : Polarized w a Q B)
    (hT : hodgeTorus w a B ⊆ G) (hI : ∀ e ∈ Γ, e.integral)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    (hN : ∀ e ∈ Γ, MapsTo e.act G G) (D : LineDetector G) :
    (D.vector '' (Γ : Set (RationalChange r))).Finite := by
  obtain ⟨F, hF⟩ := finite_balanced_near_frame hB.mem_polarizedFrames D.m D.k (pair D.m D.k Q D.v D.v).re
  apply F.finite_toSet.subset
  rintro _ ⟨e, he, rfl⟩
  have hc : D.vector e ∈ copies Q Q D.v := ⟨e, hI e he, hQ e he, rfl⟩
  have hb := (D.containment_iff e (hI e he) hG hB.basis hT hB).mp
    (fun _ ht => hN e he (pointGroup_le w a B hG hT ht))
  exact hF.self_of_nhds B hB (fun _ => rfl) _ (D.integral_vector e (hI e he)) hb
    (congrArg Complex.re (pair_of_copy hc)).le

/-- The intersection with the integral points of G has finite index in Γ.
No bound on the index in the integral points of G is asserted. -/
theorem integralPoints_relIndex (hG : RationalGroup G) (hB : Polarized w a Q B)
    (hT : hodgeTorus w a B ⊆ G) (hI : ∀ e ∈ Γ, e.integral)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing Q (e.l.mulVec v) (e.l.mulVec u) = pairing Q v u)
    (hN : ∀ e ∈ Γ, MapsTo e.act G G) : hG.integralPoints.relIndex Γ ≠ 0 := by
  classical
  obtain ⟨D⟩ := exists_lineDetector hG
  let S := D.vector '' (Γ : Set (RationalChange r))
  letI : Finite S := (hG.finite_detector_orbit hB hT hI hQ hN D).to_subtype
  let H := hG.integralPoints.subgroupOf Γ
  let f : Γ ⧸ H → S := fun q =>
    ⟨D.vector q.out.val⁻¹, q.out.val⁻¹, Γ.inv_mem q.out.property, rfl⟩
  have hf : Function.Injective f := by
    intro u v he
    let t := u.out.val
    let s := v.out.val
    have ht : t⁻¹ * s ∈ Γ := Γ.mul_mem (Γ.inv_mem u.out.property) v.out.property
    have hv : D.vector t⁻¹ = D.vector s⁻¹ := congrArg Subtype.val he
    have hs : (t⁻¹ * s).l ∈ G := by
      apply (D.detects _).mpr
      refine ⟨(t⁻¹ * s).det_left_ne_zero, 1, one_ne_zero, ?_⟩
      rw [one_smul, RationalChange.mul_l, rho_mul, ← Matrix.mulVec_mulVec]
      change (rho D.m D.k t⁻¹.l).mulVec (D.vector s⁻¹) = D.v
      rw [← hv, D.recover]
    have hh : u.out⁻¹ * v.out ∈ H := ⟨hI _ ht, hs⟩
    exact (Quotient.out_eq u).symm.trans ((QuotientGroup.eq.mpr hh).trans (Quotient.out_eq v))
  exact Subgroup.index_ne_zero_iff_finite.mpr (Finite.of_injective f hf)

end RationalGroup

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) (hs : M.Smooth) (z : X)

/-- All integral points of the generic group, in the reference marking at z. -/
noncomputable def integralGenericGroup : Subgroup (RationalChange r) :=
  (V.rational_genericGroup hs z).integralPoints

@[simp] theorem mem_integralGenericGroup (e : RationalChange r) :
    e ∈ V.integralGenericGroup hs z ↔ e.integral ∧ e.l ∈ V.genericGroup z := Iff.rfl

theorem integralGenericGroup_relIndex (hI : ∀ e ∈ Γ, e.integral)
    (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q z) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q z) v u)
    (hN : ∀ e ∈ Γ, MapsTo e.act (V.genericGroup z) (V.genericGroup z)) :
    (V.integralGenericGroup hs z).relIndex Γ ≠ 0 :=
  (V.rational_genericGroup hs z).integralPoints_relIndex (V.polarized z z (V.covers z))
    (V.torus_subset_genericGroup z) hI hQ hN

theorem integralGenericGroup_relIndex_monodromy :
    (V.integralGenericGroup hs z).relIndex (V.monodromyGroup z) ≠ 0 := by
  refine V.integralGenericGroup_relIndex hs z ?_ ?_ (V.monodromy_maps_genericGroup z)
  · rintro _ ⟨γ, rfl⟩
    exact V.transportChange_integral γ
  · rintro _ ⟨γ, rfl⟩
    exact V.transportChange_isometry γ

end Variation
end ZilberPink.Coordinates
