import ZilberPink.BKUFiberBranchFactors

/-!
# Curve finiteness requires point finiteness on each factor

The loss on either factor at a point gives at least as
large a loss on the corresponding coordinate line.
-/

namespace ZilberPink.Coordinates

open AffineLine DualLie Set
noncomputable section
variable {P Q : Finset ℂ}

namespace Variation
open FiberBranch

variable {r s : ℕ} (V : Variation (model P) r) (W : Variation (model Q) s) (hw : W.weight = V.weight)

theorem loss_le_vertical (x : Space P) :
    V.data.a (whole _) - V.pointOrbitRank x ≤
      (V.productSum W hw).data.a (whole _) - (V.productSum W hw).data.a (vertical Q x) := by
  letI := (model P).t1
  let U := V.productSum W hw
  obtain ⟨⟨z,y⟩,⟨hz,_⟩,he⟩ := (U.domain_isGreatest (vertical Q x)).1
  change z = x at hz
  subst z
  let C := W.pullback ((model P).regular_const (model Q) y)
  have h := (C.directSum_quotient_right V hw).increment (smooth P) (le_whole (ZilberPink.point x))
  rw [domain_point,domain_point] at h
  change U.pointOrbitRank ⟨x,y⟩ - V.pointOrbitRank x ≤
    (U.horizontalSlice y).data.a (whole _) - V.data.a (whole _) at h
  rw [he,U.horizontalSlice_rank] at h
  have hh := U.domain_mono (le_whole (horizontal P y))
  have hl := h.trans (sub_le_sub_right hh _)
  dsimp only [U,Plane] at hl
  omega

theorem loss_le_horizontal (y : Space Q) :
    W.data.a (whole _) - W.pointOrbitRank y ≤
      (V.productSum W hw).data.a (whole _) - (V.productSum W hw).data.a (horizontal P y) := by
  letI := (model Q).t1
  let U := V.productSum W hw
  obtain ⟨⟨x,z⟩,⟨_,hz⟩,he⟩ := (U.domain_isGreatest (horizontal P y)).1
  change z = y at hz
  subst z
  let C := V.pullback ((model Q).regular_const (model P) x)
  have h := (W.directSum_quotient_left C hw).increment (smooth Q) (le_whole (ZilberPink.point y))
  rw [domain_point,domain_point] at h
  change U.pointOrbitRank ⟨x,y⟩ - W.pointOrbitRank y ≤
    (U.verticalSlice x).data.a (whole _) - W.data.a (whole _) at h
  rw [he,U.verticalSlice_rank] at h
  have hh := U.domain_mono (le_whole (vertical Q x))
  have hl := h.trans (sub_le_sub_right hh _)
  dsimp only [U,Plane] at hl
  omega

theorem product_curves_finite_requires_factors (h : (V.productSum W hw).curveLosses.Finite) :
    V.exceptionalPoints.Finite ∧ W.exceptionalPoints.Finite := by
  obtain ⟨x,y,hg,hx,hy⟩ := (V.product_curves_finite_iff W hw).mp h
  refine ⟨(hy.subset hg.includes.2).subset ?_,(hx.subset hg.includes.1).subset ?_⟩
  · intro z hz
    have hh := V.loss_le_vertical W hw z
    change V.pointOrbitRank z + 2 ≤ V.data.a (whole _) at hz
    change (V.productSum W hw).data.a (vertical Q z) + 2 ≤ (V.productSum W hw).data.a (whole _)
    omega
  intro z hz
  have hh := V.loss_le_horizontal W hw z
  change W.pointOrbitRank z + 2 ≤ W.data.a (whole _) at hz
  change (V.productSum W hw).data.a (horizontal P z) + 2 ≤ (V.productSum W hw).data.a (whole _)
  omega

end Variation
end
end ZilberPink.Coordinates
