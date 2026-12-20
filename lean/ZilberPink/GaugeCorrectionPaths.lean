import ZilberPink.GaugeCorrectionGlobal

/-!
# Transporting a second operation by paths
-/

namespace ZilberPink.Fuchsian

open Matrix Coordinates
noncomputable section

abbrev BinOp (r : ℕ) := Vec r → Vec r → Vec r

variable {r : ℕ} {b c : BinOp r} {A : Mat r}

def pullOp (b : BinOp r) (A : Mat r) : BinOp r :=
  fun u v => A⁻¹.mulVec (b (A.mulVec u) (A.mulVec v))

theorem bracketMap_pullOp (b : BinOp r) (h : A.det ≠ 0) : BracketMap A (pullOp b A) b := by
  intro u v
  rw [pullOp,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h),one_mulVec]

theorem BracketMap.eq_pullOp (h : BracketMap A b c) (hd : A.det ≠ 0) : b = pullOp c A := by
  funext u v
  rw [pullOp,← h u v,mulVec_mulVec,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),one_mulVec]

end
end ZilberPink.Fuchsian

namespace ZilberPink.Coordinates.Variation

open Filter Set unitInterval Fuchsian
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n} {V : Variation M r}
    {b : X → BinOp r}

theorem flatOperation_of_local (h : ∀ x, M.Near x (fun y => ∀ hy : y ∈ V.patch x,
    BracketMap (V.transition hy (V.covers y)).l (b y) (b x))) : V.FlatOperation b := by
  intro x y γ
  let a := fun t : I => M.value (γ t)
  let K := fun t : I => pullOp (b (a t)) (V.transportAlong γ t).l
  have hc : IsLocallyConstant K := by
    refine (IsLocallyConstant.iff_eventually_eq K).mpr fun t => ?_
    have ha : ∀ᶠ u in 𝓝 t, ∀ hy : a u ∈ V.patch (a t),
        BracketMap (V.transition hy (V.covers _)).l (b (a u)) (b (a t)) :=
      γ.continuous.continuousAt.eventually ((M.eventually_point_iff (a t)
        (fun w => ∀ hy : M.value w ∈ V.patch (a t),
          BracketMap (V.transition hy (V.covers _)).l (b (M.value w)) (b (a t)))).mpr (h _))
    filter_upwards [V.transportAlong_near γ t,ha] with u hv he
    obtain ⟨hv,hh⟩ := hv
    have hg := (he hv).mul (bracketMap_pullOp (b (a u)) (V.transportAlong γ u).det_left_ne_zero)
    rw [show (V.transition hv _).l * (V.transportAlong γ u).l = (V.transportAlong γ t).l from
      congrArg RationalChange.l hh] at hg
    exact hg.eq_pullOp (V.transportAlong γ t).det_left_ne_zero
  have h₀ : (RationalChange.ofLattice (LinearEquiv.refl ℤ (Fin r → ℤ))).l = 1 := by
    simp [RationalChange.ofLattice,LinearMap.toMatrix'_id]
  have he : b x = pullOp (b y) (V.transportChange γ).l := by
    have hr : pullOp (b x) 1 = b x := by funext u v; simp [pullOp]
    simpa only [K,a,Path.source,Path.target,ProjectiveModel.value_point,transportAlong_zero,
      transportAlong_one,h₀,hr] using hc.apply_eq_of_preconnectedSpace 0 1
  rw [he]
  exact bracketMap_pullOp _ (V.transportChange γ).det_left_ne_zero

end ZilberPink.Coordinates.Variation
