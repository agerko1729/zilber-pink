import ZilberPink.ACNIndex
import ZilberPink.AAIPi
import ZilberPink.ExtensionGeometryTorsion

/-!
# Principal levels three and four contain no torsion matrices
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

open PrincipalLevel

theorem RationalChange.Principal.eq_one {e : RationalChange r} {d : ℕ} (h : e.Principal d)
    (hd : d = 3 ∨ d = 4) (he : IsOfFinOrder e) : e = 1 := by
  obtain ⟨A,hA,hL⟩ := h
  obtain ⟨k,hk,he⟩ := he.exists_pow_eq_one
  have hv : cast ℂ (A^k) = (1 : Mat r) := by
    rw [map_pow,hA,← RationalChange.pow_l,he,RationalChange.one_l]
  apply RationalChange.eq_of_left_eq
  rw [RationalChange.one_l,← hA]
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [Matrix.one_mulVec]
  exact hL.fixed hd hk (by rw [hv,Matrix.one_mulVec])

namespace Variation

variable [IrreducibleSpace X] (V : Variation M r)

theorem free_of_free_at {y : X} (hfree : ∀ e ∈ V.monodromyGroup y, IsOfFinOrder e → e = 1)
    (z : X) : ∀ e ∈ V.monodromyGroup z, IsOfFinOrder e → e = 1 := by
  letI := M.pathConnected_points
  rintro _ ⟨γ,rfl⟩ hγ
  let δ := PathConnectedSpace.somePath (M.point z) (M.point y)
  let e := MulAut.conj (V.transportChange δ)
  have hm : e (V.transportChange γ) ∈ V.monodromyGroup y := by
    refine ⟨δ.symm.trans (γ.trans δ),?_⟩
    change _ = V.transportChange δ * V.transportChange γ * (V.transportChange δ)⁻¹
    rw [transportChange_trans_mul,transportChange_trans_mul,transportChange_symm]
  have hi : Injective e.toMonoidHom := e.injective
  exact e.injective ((hfree _ hm (hi.isOfFinOrder_iff.mpr hγ)).trans (map_one e).symm)

end Variation

end
end ZilberPink.Coordinates
