import ZilberPink.SpinDimensionCriterion
import ZilberPink.SpinRotateFixed
import ZilberPink.PermutedSpinLive
import ZilberPink.MUFlags
import ZilberPink.GermAnalytic

/-! A fixed rational correspondence between two moving ternary flags has one local equation. -/

namespace ZilberPink.Fuchsian.SpinSquare.Dimension

open Coordinates Matrix Set Function Filter
open scoped Topology
noncomputable section

variable {A : ModelObj} {r : ℕ} {W : Variation A.M r} {x : A.X}

theorem Frame.matches_self (F : Frame) : F.Matches F := by
  refine ⟨1,⟨1,one_ne_zero,?_⟩,?_⟩
  · change ∀ u v, pairing F.Q ((1:Mat 3).mulVec u) ((1:Mat 3).mulVec v) = 1 * pairing F.Q u v
    simp
  change (1:Mat 3).mulVec '' piece F.label F.H 1 = piece F.label F.H 1
  simp only [show (1:Mat 3).mulVec = id from funext one_mulVec,image_id]

private theorem of_high {F G : Frame} {e : RationalChange 3} (h : Cross.Similarity F.Q G.Q e)
    {v : Vec 3} (hn : v ≠ 0) (hv : v ∈ piece F.label F.H 1) (hw : e.l.mulVec v ∈ piece G.label G.H 1) :
    F.Matches G := by
  have he : WeightZeroMap e.l F.label F.H G.label G.H := by
    intro z _
    rw [←h.torus F.polarized G.polarized F.shape G.shape hn hv hw,RationalChange.act,mul_assoc,e.vl,mul_one]
  exact ⟨e,h,he.piece_image e.det_left_ne_zero F.polarized.basis G.polarized.basis 1⟩

structure HighGerm (A : ModelObj) (F : A.X → Frame) (x : A.X) where
  v : A.X → Vec 3
  analytic : A.M.GermAnalytic v x
  high : A.M.Near x (fun y => v y ≠ 0 ∧ v y ∈ piece (F y).label (F y).H 1)
  form : A.M.Near x (fun y => (F y).Q = (F x).Q)

variable {F G : A.X → Frame} (u : HighGerm A F x) (v : HighGerm A G x)

theorem HighGerm.null : A.M.Near x (fun y => pairing (F x).Q (u.v y) (u.v y) = 0) := by
  refine (u.high.and u.form).mono fun y hy => ?_
  rw [←hy.2]
  exact (F y).polarized.orthogonal 1 1 _ _ hy.1.2 hy.1.2 (by norm_num)

include u v in
theorem HighGerm.exists_equation (h : (F x).Matches (G x)) :
    ∃ f : A.X → ℂ, A.M.GermAnalytic f x ∧ f x = 0 ∧ A.M.Near x (fun y => f y = 0 → (F y).Matches (G y)) := by
  obtain ⟨e,he,ht⟩ := h
  obtain ⟨J⟩ := Rotation.exists_indices (G x).polarized (G x).shape
  let p := Rotation.component (G x).H J.i
  let q := Rotation.component (G x).H J.j
  let E := e.l.mulVecLin.toContinuousLinearMap
  let w := E ∘ u.v
  have ha : A.M.GermAnalytic w x := u.analytic.comp (E.analyticAt _)
  have hw : w x ∈ piece (G x).label (G x).H 1 := ht ▸ mem_image_of_mem _ u.high.self.2
  have hn : w x ≠ 0 := by
    intro hh
    change e.l.mulVec (u.v x) = 0 at hh
    have hh' := congrArg e.v.mulVec hh
    rw [mulVec_mulVec,e.vl,one_mulVec,mulVec_zero] at hh'
    exact u.high.self.1 hh'
  obtain ⟨hi,hj,_⟩ := J.top (G x).polarized.basis hn hw
  obtain ⟨hi',hj',_⟩ := J.top (G x).polarized.basis v.high.self.1 v.high.self.2
  let K := fun z : Vec 3 × Vec 3 => p z.1 * q z.2 - q z.1 * p z.2
  have hK : AnalyticAt ℂ K (w x,v.v x) :=
    (((p.analyticAt _).comp analyticAt_fst).mul ((q.analyticAt _).comp analyticAt_snd)).sub
      (((q.analyticAt _).comp analyticAt_fst).mul ((p.analyticAt _).comp analyticAt_snd))
  obtain ⟨B⟩ := A.smooth.2.exists_local_plot x
  refine ⟨K ∘ (fun y => (w y,v.v y)),(ha.prod B v.analytic).comp hK,?_,?_⟩
  · simp only [Function.comp_apply,K,q,hj,hj',zero_mul,mul_zero,sub_self]
  have h₁ := (ha.comp (p.analyticAt _)).continuousAt.eventually_ne hi
  have h₂ := (v.analytic.comp (p.analyticAt _)).continuousAt.eventually_ne hi'
  have h₃ : A.M.Near x (fun y => p (w y) ≠ 0 ∧ p (v.v y) ≠ 0) :=
    (A.M.eventually_point_iff x _).mp (h₁.and h₂)
  refine (((u.high.and v.high).and (u.form.and v.form)).and ((u.null.and v.null).and h₃)).mono fun y hy hzero => ?_
  obtain ⟨⟨⟨hu,hv⟩,hF,hG⟩,⟨hnu,hnv⟩,hw,hv'⟩ := hy
  have h₄ : Cross.Similarity (F y).Q (G y).Q e := by rwa [hF,hG]
  obtain ⟨d,_,hd⟩ := he
  have h₅ : pairing (G x).Q (w y) (w y) = 0 := by
    change pairing (G x).Q (e.l.mulVec (u.v y)) (e.l.mulVec (u.v y)) = 0
    rw [hd,hnu,mul_zero]
  obtain ⟨c,hc⟩ := Rotation.same_ray J (G x).polarized h₅ hnv hw hv' (sub_eq_zero.mp hzero)
  apply of_high h₄ hu.1 hu.2
  change w y ∈ piece (G y).label (G y).H 1
  rw [hc]
  exact FiniteMonodromy.columns_smul hv.2 c

end
end ZilberPink.Fuchsian.SpinSquare.Dimension
