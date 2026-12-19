import ZilberPink.ACNMark
import ZilberPink.MTPullback

/-!
# Principal geometric tests on a smooth model mapping into a subvariety

The image only has to land in the subvariety and contain
the chosen maximal point. No compactness, full monodromy
or local parametrization hypothesis is needed on the model map.
-/

namespace ZilberPink.Coordinates.Variation.GenericMark

open PrincipalLevel Tensor Set
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {z : X} {Z : Subvariety X} (s : V.GenericMark z Z)
    {Γ : Type} [Group Γ] {τ : Γ →* Matrix (Fin r) (Fin r) ℤ_[2]} {Δ : Subgroup Γ} {d : ℕ}

variable {Y : Type} [TopologicalSpace Y] [IrreducibleSpace Y] {m : ℕ} {N : ProjectiveModel Y m}
    {f : Y → X} (hf : N.RegularInCharts M f) (hs : N.Smooth) (hZ : ∀ y, f y ∈ (Z : Set X))
    {v : Y} (hv : f v = s.x)

include hs hZ hv

theorem pullback_at_mark : (V.pullback hf).genericGroup v = V.markedGroup s.x s.x := by
  let W := V.pullback hf
  have he : W.dimPointLie v = W.data.g (whole Y) := by
    refine le_antisymm ((W.group_isGreatest _).2 ⟨v,mem_univ _,rfl⟩) ?_
    obtain ⟨w,_,hw⟩ := (W.group_isGreatest (whole Y)).1
    rw [← hw]
    change V.dimPointLie (f w) ≤ V.dimPointLie (f v)
    rw [hv,s.generic]
    exact (V.group_isGreatest Z).2 ⟨_,hZ _,rfl⟩
  rw [W.genericGroup_eq_of_max hs he]
  change V.markedGroup (f v) (f v) = _
  rw [hv]

theorem principal_pullback {e : RationalChange r} (he : e ∈ (V.pullback hf).monodromyGroup v)
    (hd : d = 3 ∨ d = 4) (hp : e.Principal d) : s.e.act e.l ∈ s.group := by
  rw [← s.group_image,← s.pullback_at_mark hf hs hZ hv]
  exact ⟨_,(V.pullback hf).principal_monodromy hs he hd hp,rfl⟩

theorem fixed_hodge_line_pullback {e : RationalChange r} (he : e ∈ (V.pullback hf).monodromyGroup v)
    (hd : d = 3 ∨ d = 4) (hp : e.Principal d)
    {G : Set (Mat r)} (D : LineDetector G) (hh : D.IsHodge V.weight V.label s.frame) :
    (rho D.m D.k (s.e.act e.l)).mulVec D.v = D.v := by
  have hi : e.integral := by
    obtain ⟨γ,rfl⟩ := he
    exact (V.pullback hf).transportChange_integral γ
  have hj : (s.e * e * s.e⁻¹).integral :=
    RationalChange.integral_comp (RationalChange.integral_comp s.integral hi) ⟨s.integral.2,s.integral.1⟩
  exact s.fixed_hodge_line D hh (e := s.e * e * s.e⁻¹)
    (s.principal_pullback hf hs hZ hv he hd hp) hj hd (hp.conjugate s.integral)

theorem geometric_of_pullback (hd : d = 3 ∨ d = 4)
    (hc : s.InLoopClosure ((V.pullback hf).monodromyGroup v) d τ Δ) :
    ∀ g ∈ Δ, (τ g).map (algebraMap ℤ_[2] ℚ_[2]) ∈ RationalLocus.points ℚ_[2] s.group :=
  s.geometric_of_principal (fun _ he hp => s.principal_pullback hf hs hZ hv he hd hp) hc

end
end ZilberPink.Coordinates.Variation.GenericMark
