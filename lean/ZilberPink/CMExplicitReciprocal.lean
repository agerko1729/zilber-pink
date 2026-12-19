import ZilberPink.CMExplicitPrincipal
import ZilberPink.LegendreReciprocalPoints

/-!
# Exact exceptional solutions of the reciprocal equation at 1728 squared

Choose the largest discriminant index among all conjugates of either
parameter. One additional automorphism brings that value to the
principal period. The companion index does not increase past the maximum.
-/

namespace ZilberPink.Legendre

open Set
noncomputable section

private theorem reciprocal_zero_of_max {x y : ℂ} (hx : x ∈ exceptional) (hy : y ∈ exceptional)
    (he : (jInvariant x-1728)*(jInvariant y-1728)=1728^2)
    (σ : ℂ ≃+* ℂ) (hm : ∀ τ : ℂ ≃+* ℂ, discIndex (τ y) ≤ discIndex (σ x)) :
    jInvariant x = 0 ∧ jInvariant y = 0 := by
  obtain ⟨τ,hτ⟩ := conjugate_dominant (exceptional_stable hx σ)
  let φ := σ.trans τ
  have hx' : jInvariant (φ x) = Delta.J (CM.principal (discIndex (σ x)))+768 := hτ
  have hy' := exceptional_stable hy φ
  have ht := congrArg φ he
  simp only [map_mul,map_sub,map_jInvariant,map_ofNat,map_pow,hx',
    ← Delta.J_patch _ (Patch.covers hy'.1 hy'.2.1)] at ht
  have hh := CM.reciprocal_principal_zero (CM.primitivePoints_subset _ (mem_discIndex (exceptional_stable hx σ)).2)
    (CM.primitivePoints_subset _ (mem_discIndex hy').2) (hm φ) ht
  have hu : jInvariant x = 0 := φ.injective (by rw [map_jInvariant,hx',hh,map_zero])
  refine ⟨hu,?_⟩
  rw [hu] at he
  linear_combination -he/1728

theorem reciprocal_j_zero {x y : ℂ} (hx : x ∈ exceptional) (hy : y ∈ exceptional)
    (he : (jInvariant x-1728)*(jInvariant y-1728)=1728^2) : jInvariant x = 0 ∧ jInvariant y = 0 := by
  classical
  have hf := (finite_conjugates (exceptional_algebraic hx)).union (finite_conjugates (exceptional_algebraic hy))
  obtain ⟨z,hz,hm⟩ := hf.toFinset.exists_max_image discIndex
    ⟨x,hf.mem_toFinset.mpr (Or.inl ⟨RingEquiv.refl _,rfl⟩)⟩
  rcases hf.mem_toFinset.mp hz with ⟨σ,rfl⟩ | ⟨σ,rfl⟩
  · exact reciprocal_zero_of_max hx hy he σ (fun τ => hm _ (hf.mem_toFinset.mpr (Or.inr ⟨τ,rfl⟩)))
  rw [mul_comm] at he
  exact (reciprocal_zero_of_max hy hx he σ (fun τ => hm _ (hf.mem_toFinset.mpr (Or.inl ⟨τ,rfl⟩)))).symm

theorem reciprocal_exact (x y : ℂ) :
    (x ∈ exceptional ∧ y ∈ exceptional ∧ (jInvariant x-1728)*(jInvariant y-1728)=1728^2) ↔
      x^2-x+1 = 0 ∧ y^2-y+1 = 0 := by
  constructor
  · rintro ⟨hx,hy,he⟩
    obtain ⟨h,h'⟩ := reciprocal_j_zero hx hy he
    exact ⟨(jInvariant_eq_zero hx.1 hx.2.1).mp h,(jInvariant_eq_zero hy.1 hy.2.1).mp h'⟩
  rintro ⟨h,h'⟩
  have hx := Reciprocal.exceptional_of_root h
  have hy := Reciprocal.exceptional_of_root h'
  refine ⟨hx,hy,?_⟩
  rw [(jInvariant_eq_zero hx.1 hx.2.1).mpr h,(jInvariant_eq_zero hy.1 hy.2.1).mpr h']
  norm_num

end
end ZilberPink.Legendre
