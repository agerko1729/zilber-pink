import ZilberPink.PeriodRationalImageOpen

/-!
# Finite omissions on an algebraic curve
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set TopologicalSpace

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] [IrreducibleSpace T] {n m : ℕ}
  {M : ProjectiveModel X n} (N : ProjectiveModel T m)

include N in
theorem finite_proper_curve {C : Subvariety T} (hd : sdim C ≤ 1) {S : Set T}
    (hS : IsClosed S) (hsub : S ⊆ (C : Set T)) (hne : ¬ (C : Set T) ⊆ S) : S.Finite := by
  letI := N.t1
  letI := N.noetherian
  obtain ⟨F,hF,hcl,hir,he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hS
  rw [he]
  apply hF.sUnion
  intro B hB
  let Z : Subvariety T := ⟨B,hir B hB,hcl B hB⟩
  have hz : (Z : Set T) ⊆ S := he.symm ▸ subset_sUnion_of_mem hB
  have hlt : Z < C := lt_of_le_of_ne (hz.trans hsub) (fun he => hne (he ▸ hz))
  obtain ⟨x,hx⟩ := (hir B hB).1
  have hle : ZilberPink.point x ≤ Z := singleton_subset_iff.mpr hx
  have heq : ZilberPink.point x = Z := by
    by_contra h
    have h₀ : 0 ≤ sdim (ZilberPink.point x) := Int.natCast_nonneg _
    have h₁ := sdim_strictMono (N.height_lt_top (whole T)) (lt_of_le_of_ne hle h)
    have h₂ := sdim_strictMono (N.height_lt_top (whole T)) hlt
    omega
  change (Z : Set T).Finite
  rw [← heq]
  exact finite_singleton x

variable {N}

theorem RegularInCharts.finite_omitted_of_image_dim {f : X → T} (hf : M.RegularInCharts N f)
    (Y : Subvariety X) (hd : sdim (hf.imageClosure Y) ≤ 1) :
    ((hf.imageClosure Y : Set T) \ f '' (Y : Set X)).Finite := by
  obtain ⟨U,hU,⟨x,hx,hux⟩,h⟩ := hf.exists_open_in_image Y
  have hn : ¬ (hf.imageClosure Y : Set T) ⊆ (hf.imageClosure Y : Set T) \ U := fun he => (he hx).2 hux
  exact (N.finite_proper_curve hd ((hf.imageClosure Y).isClosed.sdiff hU) diff_subset hn).subset
    fun y hy => ⟨hy.1,fun he => hy.2 (h ⟨hy.1,he⟩)⟩

end ZilberPink.Coordinates.ProjectiveModel
