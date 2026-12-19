import ZilberPink.CuspLatticeLogs
import ZilberPink.CuspTensorMonodromy

/-! # The boundary pencil in a changed flat marking and polarization -/

namespace ZilberPink.Coordinates.Variation.PowerCusp

open Matrix JointCusp NormedSpace Filter

variable {X : Type} [TopologicalSpace X] {n r k d : ℕ} {M : ProjectiveModel X n}
    {V W : Variation M r} {f : Vec k × Vec d → X} (P : V.PowerCusp f)

theorem common_change (hk : 0 < k) (hc : P.Common) (e : RationalChange r) (ha : W.label = V.label)
    (hf : ∀ {x : X} (γ : Path (M.point x) (M.point P.center)),
      (W.transportedFrame γ).val = e.l * (V.transportedFrame γ).val)
    (hm : ∀ γ : Path (M.point P.center) (M.point P.center), (W.transportChange γ).l = e.act (V.transportChange γ).l) :
    ∃ R : W.PowerCusp f, R.Common := by
  let N := e.act ∘ P.N
  let H := fun x => e.l * P.H x
  have hn : Logs N := P.logs.change e
  have ht (x) (hx : x ∈ region k d) :
      ∃ γ : Path (M.point (f (power P.m (down x.1),x.2))) (M.point P.center), (W.transportedFrame γ).val = H x := by
    obtain ⟨γ,hγ⟩ := P.transport x hx
    exact ⟨γ,(hf γ).trans (congrArg _ hγ)⟩
  choose γ hγ using V.monodromy_of_pencil P.pencils P.transport
  have he (i) : exp (N i) = (W.transportChange (γ i)).l := by
    rw [hm,hγ]
    exact change_exp e (P.N i)
  have h : Pencils W.weight W.label (W.Q P.center) H (fun i => exp (N i)) := by
    refine ⟨?_,?_,?_,?_⟩
    · intro x hx
      obtain ⟨δ,hδ⟩ := ht x hx
      refine ⟨hδ ▸ W.polarized_transportedFrame δ,?_⟩
      intro l u hu h₀
      obtain ⟨S,hS⟩ := (P.pencils.marked _ hx).2 u hu h₀
      rw [ha]
      exact ⟨_,hS.of_change e.l e.det_left_ne_zero (Eventually.of_forall fun _ _ => (columnSpace_mul ..).symm)⟩
    · intro x hx i
      change e.l * P.H _ = exp (e.act (P.N i)) * (e.l * P.H x)
      rw [P.pencils.shift _ hx,change_exp,← mul_assoc,← mul_assoc,change_mul]
    · intro i
      change (exp (N i)).map _ = exp (N i)
      rw [he]
      exact (W.transportChange (γ i)).map_l_aut (starRingAut (R := ℂ))
    intro i u v
    change pairing _ ((exp (N i)).mulVec u) ((exp (N i)).mulVec v) = _
    rw [he]
    exact W.transportChange_isometry (γ i) u v
  obtain ⟨F,hF⟩ := h.exists_unwinds hn hk
  obtain ⟨D,hD⟩ := hc
  obtain ⟨E⟩ := WeightEstimate.exists_chains (hn.rational_ray 1) (nilpotent_generator hn.commute hn.nilp _)
  exact ⟨⟨P.center,H,F,P.m,N,P.positive,hn,h,hF,ht⟩,E,hD.change e P.logs E⟩

end ZilberPink.Coordinates.Variation.PowerCusp
