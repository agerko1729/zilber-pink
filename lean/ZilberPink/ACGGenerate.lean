import ZilberPink.ACGAgreement

/-!
# A geometric subgroup and one arithmetic fiber
-/

namespace ZilberPink.Coordinates.Tensor.LineDetector

open Set DyadicOrbit.MatrixRows

variable {Γ : Type} [Group Γ] {r : ℕ} {G : Set (Mat r)} (D : LineDetector G)
    {τ : Γ →* Matrix (Fin r) (Fin r) ℤ_[2]}

theorem stable_subgroup (h : D.IsStable τ) (H : Subgroup Γ) :
    D.IsStable (τ.comp H.subtype) := fun g => h g.val

private def imageGroup (hG : RationalGroup G) (T : Γ →* Mat r) : Subgroup Γ where
  carrier := T ⁻¹' G
  one_mem' := by change T 1 ∈ G; rw [map_one]; exact hG.one_mem
  mul_mem' {x y} hx hy := by change T (x*y) ∈ G; rw [map_mul]; exact hG.mul_mem _ hx _ hy
  inv_mem' {x} hx := by
    change T x⁻¹ ∈ G
    obtain ⟨S,hS,he,_⟩ := hG.inverse_mem _ hx
    have ht : T x⁻¹ = S := by rw [← mul_one (T x⁻¹),← he,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]
    rwa [ht]

theorem isStable_of_generate {H K : Subgroup Γ} (he : H ⊔ K = ⊤)
    (h : D.IsStable (τ.comp H.subtype)) (k : D.IsStable (τ.comp K.subtype)) : D.IsStable τ := by
  obtain ⟨f⟩ := padic_complex_embedding 2
  let T := inComplex τ f
  let S := imageGroup D.rational T
  have ht (L : Subgroup Γ) (hl : D.IsStable (τ.comp L.subtype)) : L ≤ S :=
    fun g hg => (D.isStable_iff _ f).mp hl (mem_range_self (⟨g,hg⟩ : L))
  have hall : ⊤ ≤ S := he ▸ sup_le (ht H h) (ht K k)
  apply (D.isStable_iff τ f).mpr
  rintro _ ⟨g,rfl⟩
  exact hall (Subgroup.mem_top g)

end ZilberPink.Coordinates.Tensor.LineDetector
