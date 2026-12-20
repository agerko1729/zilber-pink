import ZilberPink.CommensurableConjugate
import ZilberPink.IntegralGeneric

/-!
# Finitely many corrections for a rational lattice change

For any integral subgroup one can correct its elements on the left
inside the same subgroup to make their conjugates integral. The
finite list of corrections depends only on the group and the change.
-/

namespace ZilberPink.Coordinates.RationalChange

noncomputable section

variable {r : ℕ}

theorem exists_finite_corrections (e : RationalChange r) (H : Subgroup (RationalChange r))
    (hH : ∀ g ∈ H, g.integral) :
    ∃ S : Finset (RationalChange r), ∀ g ∈ H, ∃ h ∈ S, h ∈ H ∧ (e*(h*g)*e⁻¹).integral := by
  classical
  let G := (rational_GL (r:=r)).integralPoints
  have hI (g : RationalChange r) (hg : g.integral) : g ∈ G := ⟨hg,g.det_left_ne_zero⟩
  have hc := e⁻¹.commensurable_of_conjugate_integral (H:=G) (K:=G)
    (fun _ h => h.1) (fun _ h => h.1) (fun _ _ h => hI _ h) (fun _ _ h => hI _ h)
  have hle : H ≤ G := fun g hg => hI g (hH g hg)
  let K := (e⁻¹.conjugateGroup G).subgroupOf H
  have hk : K.index ≠ 0 := fun hh => hc.1 (Subgroup.relIndex_eq_zero_of_le_right hle hh)
  letI : Finite (H ⧸ K) := Subgroup.index_ne_zero_iff_finite.mp hk
  letI := Fintype.ofFinite (H ⧸ K)
  let f : H ⧸ K → RationalChange r := fun a => a.out.val⁻¹
  refine ⟨Finset.univ.image f,fun g hg => ?_⟩
  let b : H := ⟨g,hg⟩
  let a : H ⧸ K := b
  have h : a.out⁻¹ * b ∈ K := QuotientGroup.eq.mp (Quotient.out_eq a)
  change f a * g ∈ e⁻¹.conjugateGroup G at h
  rw [mem_conjugateGroup,inv_inv] at h
  exact ⟨f a,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩,H.inv_mem a.out.property,h.1⟩

end
end ZilberPink.Coordinates.RationalChange
