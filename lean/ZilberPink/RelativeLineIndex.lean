import ZilberPink.RelativeLineComparison

/-!
# Finite index on total groups from finite index in the fiber
-/

namespace ZilberPink.Coordinates

open Function
noncomputable section

private theorem coset_decomposition {G H : Type} [Group G] [Group H] (φ : H →* G)
    (F : CosetFrames φ.range) (g : G) : ∃ (i : Fin F.q) (h : H), F.rep i * φ h = g := by
  let i := F.coset.symm (QuotientGroup.mk g)
  have hi : (F.rep i)⁻¹ * g ∈ φ.range :=
    QuotientGroup.eq.mp ((F.represents i).trans (F.coset.apply_symm_apply _))
  obtain ⟨h,hh⟩ := hi
  exact ⟨i,h,by rw [hh,mul_inv_cancel_left]⟩

theorem finiteIndex_of_extensions {U G B T V : Type} [Group U] [Group G] [Group B] [Group T] [Group V]
    (φ : U →* G) (p : G →* B) (s : B →* G) (f : T →* G) (q : V →* T)
    (hs : RightInverse s p) (hf : f.range = p.ker) (h : ∀ v, f (q v) ∈ φ.range)
    (hp : (p.comp φ).range.FiniteIndex) (hq : q.range.FiniteIndex) : φ.range.FiniteIndex := by
  letI := hp
  letI := hq
  obtain ⟨P⟩ := exists_cosetFrames (p.comp φ).range
  obtain ⟨Q⟩ := exists_cosetFrames q.range
  let c : Fin P.q × Fin Q.q → G := fun t => s (P.rep t.1) * f (Q.rep t.2)
  have hc (g : G) : ∃ t, (c t)⁻¹ * g ∈ φ.range := by
    obtain ⟨i,a,ha⟩ := coset_decomposition (p.comp φ) P (p g)
    have he : (s (P.rep i))⁻¹ * g * (φ a)⁻¹ ∈ f.range := by
      rw [hf]
      change p ((s (P.rep i))⁻¹ * g * (φ a)⁻¹) = 1
      rw [map_mul,map_mul,map_inv,map_inv,hs _,← ha,MonoidHom.comp_apply,inv_mul_cancel_left,mul_inv_cancel]
    obtain ⟨b,hb⟩ := he
    obtain ⟨j,u,hu⟩ := coset_decomposition q Q b
    refine ⟨(i,j),?_⟩
    have hg : (s (P.rep i))⁻¹ * g = f b * φ a := by rw [hb,inv_mul_cancel_right]
    change (s (P.rep i) * f (Q.rep j))⁻¹ * g ∈ φ.range
    rw [mul_inv_rev,mul_assoc,hg,← hu,map_mul,mul_assoc,inv_mul_cancel_left]
    exact φ.range.mul_mem (h u) ⟨a,rfl⟩
  rw [Subgroup.finiteIndex_iff_finite_quotient]
  refine Finite.of_surjective (fun t => (QuotientGroup.mk (c t) : G ⧸ φ.range)) fun x => ?_
  obtain ⟨t,ht⟩ := hc x.out
  exact ⟨t,(QuotientGroup.eq.mpr ht).trans (Quotient.out_eq x)⟩

namespace FaithfulSpread.Comparison

variable {A B : ModelObj} {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f) {z : A.X}
    {D : FaithfulSpread A z} {E : FaithfulSpread B (f z)} (H : Comparison (f := f) D E)

theorem finiteIndex (hi : (hf.loops z).range.FiniteIndex) : H.totalMap.range.FiniteIndex :=
  finiteIndex_of_extensions H.totalMap E.toPointedSpread.baseLoops E.toPointedSpread.sectionLoops
    E.toPointedSpread.fiberLoops (hf.loops z) E.toPointedSpread.split_loops E.exact_loops
    (fun v => ⟨_,H.on_fiber hf v⟩) H.finite_projection hi

end FaithfulSpread.Comparison
end
end ZilberPink.Coordinates
