import ZilberPink.PhysicalIndexCentralizer
import ZilberPink.HodgeResidueMap
import ZilberPink.PartialTransport

/-!
# Reading the period of a logarithmic marking along a loop
-/

namespace ZilberPink.Fuchsian.Physical

open Matrix Coordinates Filter HodgeMinors unitInterval Energy.Hermitian.EndCover
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} {V : Variation M d}
    {f : ℂ → X} {p : ℂ} {r : ℝ} {x : X} {T : RationalChange d} (G : V.LogPuncture p r f x T)

include G in
theorem codim_along {y : M.Points} (γ : Path y y) {z : I → ℂ} (hc : Continuous z)
    (hn : ∀ t, ‖Complex.exp (z t)‖ ≤ 1)
    (he : ∀ t, M.value (γ t) = f (powerDisk p r 1 (Complex.exp (z t))))
    (hp : z 1 = z 0 + turn ∨ z 0 = z 1 + turn) :
    Scott.codim (V.transportChange γ).l = Scott.codim T.l := by
  let K := fun t => (G.marking (z t)).l * (V.transportAlong γ t).l
  have hK : IsLocallyConstant K := by
    refine (IsLocallyConstant.iff_eventually_eq K).mpr fun t => ?_
    filter_upwards [hc.continuousAt.eventually (G.marking_near (hn t)),V.transportAlong_near γ t]
      with u hu hv
    obtain ⟨hv,hw⟩ := hv
    simp only [Function.comp_apply,← he] at hu
    have hx : V.patchMatrix (M.value (γ t)) (M.value (γ u)) * (V.transportAlong γ u).l =
        (V.transportAlong γ t).l := congrArg RationalChange.l hw
    unfold K
    rw [hu,mul_assoc,hx]
  have h₀ : (RationalChange.ofLattice (LinearEquiv.refl ℤ (Fin d → ℤ))).l = 1 := by
    simp [RationalChange.ofLattice,LinearMap.toMatrix'_id]
  have hh : (G.marking (z 1)).l * (V.transportChange γ).l = (G.marking (z 0)).l := by
    simpa only [K,Variation.transportAlong_one,Variation.transportAlong_zero,h₀,mul_one]
      using hK.apply_eq_of_preconnectedSpace 1 0
  rcases hp with h|h
  · rw [h,G.marking_shift (hn 0),RationalChange.mul_l,RationalChange.inv_l,mul_assoc] at hh
    have ht := congrArg (T.l * ·) hh
    simp only [← mul_assoc T.l T.v,T.lv,one_mul] at ht
    exact Similar.codim_eq ⟨_,(G.marking (z 0)).det_left_ne_zero,ht.symm⟩
  rw [h,G.marking_shift (hn 1),RationalChange.mul_l,RationalChange.inv_l,← inv_eq_right_inv T.lv] at hh
  exact (Similar.codim_eq ⟨_,(G.marking (z 1)).det_left_ne_zero,hh.symm⟩).trans (codim_inv T.det_left_ne_zero)

end
end ZilberPink.Fuchsian.Physical
