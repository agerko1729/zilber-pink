import ZilberPink.ACNIndex

/-! A compatible system of local bases modulo l trivializes the monodromy modulo l. -/

namespace ZilberPink.Coordinates.Variation

open Filter unitInterval PrincipalLevel
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r l : ℕ} {M : ProjectiveModel X n} (V : Variation M r)

theorem principal_of_frames (F : X → X → (Matrix (Fin r) (Fin r) (ZMod l))ˣ)
    (hc : ∀ i x, x ∈ V.patch i → M.Near x (fun y => F i y = F i x))
    (he : ∀ i j x, x ∈ V.patch i → x ∈ V.patch j →
      cast (ZMod l) (V.change i j x) * (F j x).val = (F i x).val)
    (z : X) (e : RationalChange r) (h : e ∈ V.monodromyGroup z) : e.Principal l := by
  obtain ⟨γ,rfl⟩ := h
  let P := fun t : I => M.value (γ t)
  let A := fun t => cast (ZMod l) (V.liftMatrix γ t)
  let B := fun t => F (P t) (P t)
  let g := fun t => ((B t)⁻¹).val * A t
  have hl : IsLocallyConstant g := by
    apply (IsLocallyConstant.iff_eventually_eq g).mpr
    intro t
    have ht : ∀ᶠ y in 𝓝 (γ t), F (P t) (M.value y) = B t :=
      (M.eventually_point_iff (P t) _).mpr (hc _ _ (V.covers _))
    filter_upwards [V.liftMatrix_near_in γ t (P t) (V.covers _),
      (γ.continuous.tendsto t).eventually ht] with u hu hv
    let C := cast (ZMod l) (V.change (P t) (P u) (P u))
    have ha : C * A u = A t := by
      unfold C A
      rw [← map_mul, hu.2, V.id_change _ _ (V.covers _), one_mul]
    have hb : C * (B u).val = (B t).val := (he _ _ _ hu.1 (V.covers _)).trans (congrArg Units.val hv)
    have hd : ((B u)⁻¹).val = ((B t)⁻¹).val * C := by
      calc
        _ = ((B t)⁻¹).val * (B t).val * ((B u)⁻¹).val := by simp
        _ = _ := by rw [← hb]; simp [mul_assoc]
    unfold g
    rw [hd,mul_assoc,ha]
  have ht := hl.apply_eq_of_preconnectedSpace 1 0
  simp only [g,B,A,P,Path.target,Path.source,M.value_point,liftMatrix_one,liftMatrix_zero,map_one,mul_one] at ht
  refine ⟨LinearMap.toMatrix' (V.latticeTransport γ).toLinearMap,rfl,?_⟩
  have h' := congrArg ((F z z).val * ·) ht
  simpa [AtLevel,← mul_assoc] using h'

end
end ZilberPink.Coordinates.Variation
