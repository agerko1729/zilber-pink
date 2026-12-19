import ZilberPink.AAEVelocity
import ZilberPink.ImmersedDerivative
import ZilberPink.GermAnalytic

/-!
# A normalized basis from an immersed subvariety chart
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n m k : ℕ} {M : ProjectiveModel X n}
    {Y : Subvariety X} {y : X} (B : M.ImmersedPlot Y y k)
    {j : Fin n} {F : X → Vec m} {P : Matrix (Fin n) (Fin m) ℂ}

structure ImmersedPlot.GraphBasis (j : Fin n) (F : X → Vec m) (P : Matrix (Fin n) (Fin m) ℂ)
    (s : Fin k → Fin n) (W : Matrix (Fin m) (Fin k) ℂ) : Prop where
  one : (P * W).submatrix s id = 1
  bound : ∀ i l, ‖(P * W) i l‖ ≤ 1
  lifts : ∀ l, ∃ t, W.col l = fderiv ℂ (F ∘ B.g) 0 t ∧ (P * W).col l = fderiv ℂ (M.chart j ∘ B.g) 0 t

theorem ImmersedPlot.exists_graphBasis (hj : M.rep y j ≠ 0) (hF : M.GermAnalytic F y)
    (hp : M.Near y (fun x => P.mulVec (F x) = M.chart j x)) :
    ∃ s W, B.GraphBasis j F P s W := by
  let G := fderiv ℂ (F ∘ B.g) 0
  let H := fderiv ℂ (M.chart j ∘ B.g) 0
  let π := P.mulVecLin.toContinuousLinearMap
  have hh : M.Near (B.g 0) (fun t => π (F t) = M.chart j t) := by rw [B.center]; exact hp
  have he : π ∘ (F ∘ B.g) =ᶠ[𝓝 0] M.chart j ∘ B.g := B.plot.eventually_of_near hh
  have hd := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ π.differentiableAt ((B.center.symm ▸ hF).plot B.plot).differentiableAt,π.fderiv] at hd
  let A := LinearMap.toMatrix' H.toLinearMap
  have hi : LinearIndependent ℂ A.col := by
    apply Matrix.mulVec_injective_iff.mp
    intro u v he
    apply B.injective_chart hj
    simpa only [A,LinearMap.toMatrix'_mulVec] using he
  obtain ⟨s,hs,hb⟩ := Precision.exists_bounded_columns A hi
  let R := (A.submatrix s id)⁻¹
  let W : Matrix (Fin m) (Fin k) ℂ := fun i l => G (R.col l) i
  have hh (l) : (P * W).col l = H (R.col l) := DFunLike.congr_fun hd (R.col l)
  have h : P * W = A * R := by
    ext i l
    change (P * W).col l i = A.mulVec (R.col l) i
    rw [hh,show A = LinearMap.toMatrix' H.toLinearMap from rfl,LinearMap.toMatrix'_mulVec]
    rfl
  refine ⟨s,W,?_,?_,fun l => ⟨R.col l,rfl,hh l⟩⟩
  · rw [h]
    exact Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs)
  rwa [h]

end
end ZilberPink.Coordinates.ProjectiveModel
