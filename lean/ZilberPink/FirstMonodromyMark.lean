import ZilberPink.FirstMonodromyMoving
import ZilberPink.FirstMonodromyTranslate

/-! In a moving marked fiber the initial infinitesimal value accounts
for both the derivative of the frame and the velocity of the mark. -/

namespace ZilberPink.Fuchsian.Infinitesimal

open Coordinates PathCover Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℂ Z] {r : ℕ}
    {P P' Q : Finset ℂ} {x : punctured P} {S : Set (Path x x)}
    {A : Z × ℂ → Mat r} {L : Z → Mat r} {a : Z} {e : Z → ℂ}

def translateFamily (A : Z × ℂ → Mat r) (e : Z → ℂ) (p : Z × ℂ) := A (p.1,p.2+e p.1)

theorem analytic_translateFamily {z : ℂ} (ha : AnalyticAt ℂ A (a,z+e a)) (he : AnalyticAt ℂ e a) :
    AnalyticAt ℂ (translateFamily A e) (a,z) :=
  ha.comp_of_eq (analyticAt_fst.prod (analyticAt_snd.add (he.comp_of_eq analyticAt_fst rfl))) rfl

theorem translateFamily_derivative {z : ℂ} (ha : AnalyticAt ℂ A (a,z+e a))
    (he : AnalyticAt ℂ e a) (v : Z) :
    fderiv ℂ (translateFamily A e) (a,z) (v,0) =
      fderiv ℂ A (a,z+e a) (v,0) + (fderiv ℂ e a v) • deriv (fun t => A (a,t)) (z+e a) := by
  let p := (a,z)
  let F := ContinuousLinearMap.fst ℂ Z ℂ
  let G := ContinuousLinearMap.snd ℂ Z ℂ
  let J := fun t : Z × ℂ => (t.1,t.2+e t.1)
  have hh := ha.differentiableAt.hasFDerivAt.comp (f:=J) p
    (F.hasFDerivAt.prodMk (G.hasFDerivAt.add (he.differentiableAt.hasFDerivAt.comp (f:=F) p F.hasFDerivAt)))
  have h := congrArg (fun f : Z × ℂ →L[ℂ] Mat r => f (v,0)) hh.fderiv
  change fderiv ℂ (translateFamily A e) (a,z) (v,0) = fderiv ℂ A (a,z+e a) (v,0+fderiv ℂ e a v) at h
  have hj : HasDerivAt (fun t => A (a,t)) (fderiv ℂ A (a,z+e a) (0,1)) (z+e a) :=
    ha.differentiableAt.hasFDerivAt.comp_hasDerivAt (z+e a) ((hasDerivAt_const _ a).prodMk (hasDerivAt_id' _))
  let M := fderiv ℂ A (a,z+e a)
  let c := fderiv ℂ e a v
  calc
    _ = M ((v,0) + c • (0,1)) := h.trans (congrArg M (by simp [c]))
    _ = M (v,0) + c • M (0,1) := by rw [map_add,map_smul]
    _ = _ := congrArg (fun W : Mat r => M (v,0) + c • W) hj.deriv.symm

theorem MovingTests.mark_kernel [Fintype S] (h : MovingTests Q x S)
    (hp : ∀ z, z ∉ Q ↔ z+e a ∉ P') (he : AnalyticAt ℂ e a) (ha : ∀ z ∉ P', AnalyticAt ℂ A (a,z))
    (hl : AnalyticAt ℂ L a) (hd : (L a).det ≠ 0) (v : Z) :
    v ∈ (fderiv ℂ (loopTuple S (translateFamily A e) L) a).toLinearMap.ker ↔
      Framed P' (fun z => A (a,z)) (fun z => fderiv ℂ A (a,z) (v,0)) (x.val+e a)
        (fderiv ℂ L a v * (L a)⁻¹ - fderiv ℂ e a v • A (a,x.val+e a)) := by
  have ht := h.kernel (fun z hz => analytic_translateFamily (ha _ ((hp z).mp hz)) he) hl hd v
  let C := fun z : ℂ => fderiv ℂ (translateFamily A e) (a,z-e a) (v,0)
  let B := fun z => fderiv ℂ A (a,z) (v,0)
  let U := fun z => A (a,z)
  have hc : (fun z => fderiv ℂ (translateFamily A e) (a,z) (v,0)) = (fun z => C (z+e a)) := by
    funext z
    simp only [C,add_sub_cancel_right]
  rw [ht,hc]
  apply (framed_translate (A:=U) (B:=C) hp).trans
  refine framed_velocity (fun z hz => ((ha z hz).comp (analyticAt_const.prod analyticAt_id)).differentiableAt)
    (B:=B) (b:=fderiv ℂ e a v) ?_
  intro z hz
  have hk := translateFamily_derivative (z:=z-e a) (by simpa using ha z hz) he v
  simpa only [sub_add_cancel] using hk

end
end ZilberPink.Fuchsian.Infinitesimal
