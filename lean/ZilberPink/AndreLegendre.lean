import ZilberPink.SchneiderConclusion
import ZilberPink.AndreSpecialCurves

/-!
# André–Oort for the Legendre square
-/

namespace ZilberPink.Legendre.PeriodSquare

open Coordinates AffineLine Set
noncomputable section

local instance : T1Space Plane := M.t1

variable {C : Subvariety Plane}

/-- The curves with infinitely many simultaneous CM parameters are the
CM coordinate lines and the rational period correspondence curves. -/
theorem infinite_iff_specialCurve (hd : sdim C ≤ 1) :
    ((C : Set Plane) ∩ simultaneous).Infinite ↔ SpecialCurve C := by
  refine ⟨fun h => ?_,SpecialCurve.infinite_CM⟩
  have ha := pair.domain_mono (le_whole C)
  rw [domain] at ha
  have hn : pair.data.a C ≠ 2 := fun he => h (finite_simultaneous hd he)
  obtain ⟨Z,hZ,hC⟩ := domain_le_one_iff.mp (show pair.data.a C ≤ 1 by omega)
  have hh : Z ≤ C := by
    by_contra hf
    exact h ((M.finite_proper_curve hZ.dimension_special.1.le C.isClosed hC hf).subset inter_subset_left)
  exact (le_antisymm hh hC) ▸ hZ

theorem dense_simultaneous : Dense simultaneous := by
  have hd : sdim (whole (Space twice)) ≤ 1 := (sdim_whole twice).le
  have hall (T : Set (Space twice)) (hT : IsClosed T) (h : ∀ x, coord x ∈ exceptional → x ∈ T) : ∀ x, x ∈ T := by
    intro x
    by_contra hn
    have hs : ¬(whole (Space twice) : Set (Space twice)) ⊆ T := fun he => hn (he (mem_univ _))
    exact infinite_CM_parameters ((L.finite_proper_curve hd hT (subset_univ _) hs).subset h)
  let T := closure simultaneous
  have ha (x : Space twice) (hx : coord x ∈ exceptional) : ∀ y, (⟨x,y⟩:Plane) ∈ T := by
    apply hall _ (isClosed_closure.preimage (L.regular_mk_left L x).continuous)
    exact fun y hy => subset_closure (show (⟨x,y⟩:Plane) ∈ simultaneous from ⟨hx,hy⟩)
  rintro ⟨x,y⟩
  exact hall _ (isClosed_closure.preimage (L.regular_mk_right L y).continuous)
    (fun t ht => ha t ht y) x

/-- Closure is taken in the Segre model's Zariski topology. -/
theorem dense_CM_iff_special :
    closure ((C : Set Plane) ∩ simultaneous) = (C : Set Plane) ↔ C ∈ pair.data.special := by
  rw [special_iff]
  constructor
  · intro h
    by_cases hw : C = whole Plane
    · exact .inl hw
    have hd := sdim_strictMono smooth_plane.1 (lt_of_le_of_ne (le_whole C) hw)
    rw [dim_plane] at hd
    by_cases hf : ((C : Set Plane) ∩ simultaneous).Finite
    · rw [hf.isClosed.closure_eq] at h
      obtain ⟨x,hx,he⟩ := (pair.domain_isGreatest C).1
      have hh : x ∈ (C : Set Plane) ∩ simultaneous := h.symm ▸ hx
      exact .inr (.inr (domain_zero_iff.mp (he.symm.trans ((rank_zero_iff x).mpr hh.2))))
    exact .inr (.inl ((infinite_iff_specialCurve (by omega)).mp hf))
  rintro (rfl | h | ⟨x,hx,hy,rfl⟩)
  · change closure (univ ∩ simultaneous) = univ
    rw [univ_inter,dense_simultaneous.closure_eq]
  · have hh := closure_minimal (show (C : Set Plane) ∩ simultaneous ⊆ C from inter_subset_left) C.isClosed
    refine subset_antisymm hh ?_
    by_contra hn
    exact h.infinite_CM ((M.finite_proper_curve h.dimension_special.1.le isClosed_closure hh hn).subset subset_closure)
  have hs : (point x : Set Plane) ⊆ simultaneous := singleton_subset_iff.mpr ⟨hx,hy⟩
  rw [inter_eq_left.mpr hs,(point x).isClosed.closure_eq]

end
end ZilberPink.Legendre.PeriodSquare
