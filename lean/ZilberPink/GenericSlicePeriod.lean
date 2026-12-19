import ZilberPink.GenericSliceTest
import ZilberPink.PeriodRationalGeneric
import ZilberPink.GenericFibers
import ZilberPink.PeriodGeometry
import ZilberPink.ArithmeticFiniteness
import ZilberPink.PeriodExcessBound
import ZilberPink.SmoothSpecial

/-!
# An immersive slice with the original generic domain dimension
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r)

open GenericSlice

theorem exists_max_outside_countable (D : Set (Set A.X)) (hc : D.Countable)
    (hd : ∀ S ∈ D, IsClosed S ∧ S ≠ univ) :
    ∃ x ∉ ⋃₀ D, V.pointOrbitRank x = V.data.a (whole A.X) := by
  let z := Classical.arbitrary A.X
  obtain ⟨Γ,hΓ,hl⟩ := V.exists_arithmeticLevel A.smooth z
  have h := V.countable_special_smooth A.smooth (V.domainGeometry A.smooth hΓ hl.domain).1
  let U := (fun Z : Subvariety A.X => (Z : Set A.X)) '' (V.data.special \ {whole A.X})
  have hu : U.Countable := (h.mono diff_subset).image _
  letI := A.M.locallyCompactSpace_points
  obtain ⟨x,_,hx⟩ := A.M.exists_avoiding_countable (whole A.X) (hc.union hu) (by
    rintro S (hS | ⟨Z,⟨_,hn⟩,rfl⟩)
    · exact ⟨(hd S hS).1,fun he => (hd S hS).2 (univ_subset_iff.mp he)⟩
    exact ⟨Z.isClosed,fun he => hn (le_antisymm (le_whole Z) he)⟩)
  refine ⟨x,fun ⟨S,hs,ht⟩ => hx ⟨S,Or.inl hs,ht⟩,?_⟩
  letI := A.M.t1
  obtain ⟨Z,hZ,hp,he⟩ := V.exists_special_above A.smooth.1 (point x)
  have hw : Z = whole A.X := by
    by_contra hn
    exact hx ⟨_,Or.inr ⟨Z,⟨hZ,hn⟩,rfl⟩,hp rfl⟩
  subst Z
  exact (V.domain_point x).symm.trans (V.domain_eq_smooth A.smooth hp he.symm)

variable {f : A.X → Line} (hf : A.M.RegularInCharts (AffineLine.model ∅) f)

include hf in
theorem exists_immersive_slice (he : V.data.p (whole A.X) = sdim (whole A.X))
    (hn : ¬(range f).Subsingleton) {T : Set Line} (ht : T.Countable) :
    ∃ t ∉ T, ∃ C ∈ maximalMembers (inside (f ⁻¹' {t})), sdim C < sdim (whole A.X) ∧
      V.data.p C = sdim C ∧ V.data.a C = V.data.a (whole A.X) := by
  letI := (AffineLine.model ∅).t1
  letI := A.M.t1
  letI := A.M.noetherian
  obtain ⟨U,hu,hu',hb⟩ := V.exists_open_fiber_bound A.smooth
  have hne (t : Line) : f ⁻¹' {t} ≠ univ := by
    intro h
    apply hn
    rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
    exact (show f x = t from h.ge (mem_univ x)).trans (show f y = t from h.ge (mem_univ y)).symm
  let D := insert Uᶜ ((fun t => f ⁻¹' {t}) '' T)
  obtain ⟨x,hx,hx'⟩ := V.exists_max_outside_countable D ((ht.image _).insert _) (by
    rintro _ (rfl | ⟨t,_,rfl⟩)
    · obtain ⟨a,ha⟩ := hu'
      exact ⟨hu.isClosed_compl,fun h => h.ge (mem_univ a) ha⟩
    exact ⟨isClosed_singleton.preimage hf.continuous,hne t⟩)
  have hm : x ∈ U := by by_contra h; exact hx ⟨Uᶜ,Or.inl rfl,h⟩
  obtain ⟨C,hC,hxC⟩ := exists_maximal_inside (isClosed_singleton.preimage hf.continuous)
    (show point x ∈ inside (f ⁻¹' {f x}) from singleton_subset_iff.mpr rfl)
  have hd := hb C ⟨x,hxC rfl,hm⟩
  refine ⟨f x,fun h => hx ⟨_,Or.inr ⟨_,h,rfl⟩,rfl⟩,C,hC,?_,le_antisymm (V.period_le_sdim C) (by omega),?_⟩
  · exact sdim_strictMono A.smooth.1 (lt_of_le_of_ne (le_whole C) fun hh =>
      hne (f x) (univ_subset_iff.mp (fun _ hy => hC.1 (hh.ge hy))))
  exact le_antisymm (V.domain_mono (le_whole C)) (hx' ▸ (V.domain_isGreatest C).2 ⟨x,hxC rfl,rfl⟩)

end Variation
end
end ZilberPink.Coordinates
