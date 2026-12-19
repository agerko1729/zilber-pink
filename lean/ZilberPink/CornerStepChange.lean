import ZilberPink.CornerStepConstant
import ZilberPink.MixedCuspLimit

/-!
# Changes of frame preserving the weight levels

We isolate the step dimension calculation in `FaceGrowthChange`
and apply it to the symmetry of the Hodge jumps.
-/

namespace ZilberPink.Coordinates.WeightEstimate.Chains

open Matrix Module Set Filter
open scoped Topology

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {N M B T : Mat r} (D : Chains N) (E : Chains M)

theorem dim_change (he : ∀ j, D.level j = E.level j) (hT : T.det ≠ 0)
    (ht : ∀ j, MapsTo T.mulVec (D.level j) (D.level j)) (p j : ℤ) : E.stepDim a (T*B) p j = D.stepDim a B p j := by
  have hi : Function.Injective T.mulVecLin := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hT))
  let f := LinearEquiv.ofBijective T.mulVecLin ⟨hi, LinearMap.surjective_of_injective hi⟩
  have hL (j) : (D.level j).map f.toLinearMap = E.level j := by
    rw [← he]
    refine Submodule.eq_of_le_of_finrank_le ?_ (f.finrank_map_eq _).ge
    rintro _ ⟨u,hu,rfl⟩
    exact ht _ hu
  have hF (p) : (stepSpace a B p).map f.toLinearMap = stepSpace a (T*B) p := by
    apply SetLike.coe_injective
    change T.mulVec '' step a B p = step a (T*B) p
    exact (columnSpace_mul ..).symm
  unfold stepDim
  rw [← hF,← hL,← Submodule.map_inf _ f.injective,f.finrank_map_eq]

theorem reflected_change (he : ∀ j, D.level j = E.level j) (hT : T.det ≠ 0)
    (ht : ∀ j, MapsTo T.mulVec (D.level j) (D.level j)) (h : E.Reflected a (T*B)) :
    D.Reflected a B := by
  have hd : B.det ≠ 0 := by intro hn; exact h.det (by rw [det_mul,hn,mul_zero])
  refine ⟨hd,fun p m => ?_⟩
  have ha := h.dim E p m
  simp only [D.dim_change E he hT ht] at ha
  exact ha

theorem LimitFiltration.reflected (h : D.LimitFiltration w a B) (hr : N.map (starRingEnd ℂ) = N) :
    D.Reflected a B := by
  have hm := h.morphism hr (fun j v hv => D.lowers_level j hv) h.lower
  exact ⟨h.det,hm.jump_shift D⟩

theorem Reflected.local_all (h : D.Reflected a B) :
    ∀ᶠ T in 𝓝 B, D.Reflected a T → ∀ p j, D.stepDim a T p j = D.stepDim a B p j := by
  classical
  let f : ℤ × ℤ → Set (Fin r) × Set D.Index := fun u => ({i | u.1 ≤ a i},{s | u.2 < D.grade s})
  have hl (u v : ℤ × ℤ) (he : f u = f v) (T : Mat r) : D.stepDim a T u.1 u.2 = D.stepDim a T v.1 v.2 := by
    have hh : stepSpace a T u.1 = stepSpace a T v.1 := by
      apply SetLike.coe_injective
      change columnSpace T _ = columnSpace T _
      exact congrArg (columnSpace T) (congrArg Prod.fst he)
    have ht : D.level u.2 = D.level v.2 := by
      have hs (s) : u.2 < D.grade s ↔ v.2 < D.grade s := Set.ext_iff.mp (congrArg Prod.snd he) s
      ext x
      simp only [D.mem_level,Below,hs]
    rw [stepDim,stepDim,hh,ht]
  have he : ∀ᶠ T in 𝓝 B, ∀ S ∈ range f, ∃ u, f u = S ∧
      (D.Reflected a T → D.stepDim a T u.1 u.2 = D.stepDim a B u.1 u.2) := by
    refine (eventually_all_finite (Set.toFinite _)).mpr ?_
    rintro _ ⟨u,rfl⟩
    exact (h.local_eq D u.1 u.2).mono fun T h => ⟨u,rfl,h⟩
  filter_upwards [he] with T hT hd p j
  obtain ⟨u,hu,h⟩ := hT _ (mem_range_self (p,j))
  exact (hl _ _ hu T).symm.trans ((h hd).trans (hl _ _ hu B))

end ZilberPink.Coordinates.WeightEstimate.Chains
