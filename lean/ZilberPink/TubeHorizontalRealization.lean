import ZilberPink.ClosedFamilyContinuityLimit
import ZilberPink.ClosedFamilyContinuityRoute
import ZilberPink.BoundaryFamilyCentral

/-! Path transport in any adapted realization agrees with the marked Hodge filtration. -/

namespace ZilberPink.Fuchsian.TotalFamily

open Set Filter Function Matrix Coordinates Infinitesimal PathCover AffineLine BoundaryFamily
open scoped Topology Matrix.Norms.Frobenius unitInterval
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open ClosedFamily
variable {P : Finset ℂ} {x y : punctured P} {V W : Variation (model P) r} {A F : ℂ → Mat r}

theorem move_eq_betti (R : Realization V A) (ha : AnalyticOnNhd ℂ A (punctured P)) (γ : Path x y) :
    (linearTable ha).transport.move γ (BoundaryFamily.mark R x) =
      BoundaryFamily.mark R y * (V.transportChange (γ.map (classicalLine P).continuous)).l := by
  have h₀ : R.bettiAlong γ 0 = BoundaryFamily.mark R x := by
    simp [Realization.bettiAlong,BoundaryFamily.mark,RationalChange.ofLattice,LinearMap.toMatrix'_id]
  rw [←h₀,(linearTable ha).endpoint (R.bettiAlong_solves γ),Realization.bettiAlong,V.transportAlong_one]
  simp only [γ.target,BoundaryFamily.mark]

theorem flat_steps_of_move {R : Realization V A} (hf : FlatForm.Adapted R F)
    (ha : AnalyticOnNhd ℂ A (punctured P)) (γ : Path x y) (p : ℤ) :
    step V.label (((linearTable ha).transport.move γ (BoundaryFamily.mark R x))⁻¹ * F y.val) p =
      step V.label (along V γ) p := by
  let δ := γ.map (classicalLine P).continuous
  have hstep := (hf.flat_steps (ClosedFamily.mark y)).self_of_nhds.2 p
  rw [PlaneVariation.line_coord] at hstep
  rw [move_eq_betti R,Matrix.mul_inv_rev,mul_assoc,along_eq]
  change step V.label ((V.transportChange δ).l⁻¹ * ((BoundaryFamily.mark R y)⁻¹ * F y.val)) p =
    step V.label ((V.transportChange δ.symm).l * V.H (ClosedFamily.mark y) (ClosedFamily.mark y)) p
  rw [V.transportChange_symm_l,Matrix.inv_eq_right_inv (V.transportChange δ).lv]
  exact step_mul_congr _ hstep

theorem same_along_of_generators {S : Set (Path x x)} (hs : Generates S)
    (hV : V.FullMonodromyLie (smooth P) (ClosedFamily.mark x)) (hw : V.weight = W.weight)
    (ha : V.label = W.label) (hq : form V x = form W x)
    (hh : ∀ γ ∈ S, V.loopMatrices (classicalLine P) x (.fromPath (.mk γ)) =
      W.loopMatrices (classicalLine P) x (.fromPath (.mk γ))) (γ : Path x y) (p : ℤ) :
    step W.label (along W γ) p = step V.label (along V γ) p := by
  have he (g : FundamentalGroup (punctured P) x) :
      V.loopMatrices (classicalLine P) x g = W.loopMatrices (classicalLine P) x g := by
    have hg : g ∈ Submonoid.closure ((fun γ => FundamentalGroup.fromPath (.mk γ)) '' S) := by rw [hs]; trivial
    induction hg using Submonoid.closure_induction with
    | mem _ h => obtain ⟨γ,hγ,rfl⟩ := h; exact hh γ hγ
    | one => rw [map_one,map_one]
    | mul _ _ _ _ h₁ h₂ => rw [map_mul,map_mul,h₁,h₂]
  have he' : V.integerPiMatrices (ClosedFamily.mark x) = W.integerPiMatrices (ClosedFamily.mark x) := by
    apply MonoidHom.ext
    intro g
    obtain ⟨u,rfl⟩ := onto_classical g
    apply Matrix.map_injective (f:=Int.castRingHom ℂ) Int.cast_injective
    exact (cast_classical V u).trans ((he u).trans (cast_classical W u).symm)
  rw [←ha]
  exact PuncturedLine.steps_eq_of_parts (W.polarized_weilFrame (route γ)).basis
    (V.polarized_weilFrame (route γ)).basis (same_weilFrame (A:=plane P) hV hw ha hq he' (route γ)) p

end
end ZilberPink.Fuchsian.TotalFamily
