import ZilberPink.BranchReference
import ZilberPink.PeriodStabilizerCount
import ZilberPink.ConjugateGroup

/-! # Transporting an integral flag stabilizer to the center of a logarithmic chart -/

namespace ZilberPink.Coordinates.Variation.PowerCusp

open Set Filter JointCusp BranchProbe PolarizedQuotient
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n k d c r p : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {f : Space k d → X} (P : V.PowerCusp f)
    {b : X} {Γ : Subgroup (RationalChange r)} (hΓ : V.monodromyGroup b ≤ Γ)
    (η : Path (M.point P.center) (M.point b))

def localGroup (Γ : Subgroup (RationalChange r)) := (V.transportChange η)⁻¹.conjugateGroup Γ

omit [IrreducibleSpace X] in
theorem local_integral (hi : ∀ e ∈ Γ, e.integral) : ∀ e ∈ P.localGroup η Γ, e.integral := by
  rintro e ⟨g,hg,rfl⟩
  let t := V.transportChange η
  have ht := V.transportChange_integral η
  change (t⁻¹ * g * t⁻¹⁻¹).integral
  rw [inv_inv]
  exact RationalChange.integral_comp (RationalChange.integral_comp (e := t⁻¹) ⟨ht.2,ht.1⟩ (hi _ hg)) ht

omit [IrreducibleSpace X] in
theorem local_isometry (hQ : ∀ e ∈ Γ, ∀ v u, pairing (V.Q b) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q b) v u) :
    ∀ e ∈ P.localGroup η Γ, ∀ v u, pairing (V.Q P.center) (e.l.mulVec v) (e.l.mulVec u) = pairing (V.Q P.center) v u := by
  intro e he v u
  let t := V.transportChange η
  let g := t * e * t⁻¹
  have hg : g ∈ Γ := by simpa only [inv_inv] using ((t⁻¹.mem_conjugateGroup Γ _).mp he)
  have ht (v u) : pairing (V.Q b) (t.l.mulVec v) (t.l.mulVec u) = pairing (V.Q P.center) v u :=
    V.transportChange_isometry η v u
  have hh (v) : t.l.mulVec (e.l.mulVec v) = g.l.mulVec (t.l.mulVec v) := by
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,← RationalChange.mul_l,← RationalChange.mul_l,show g * t = t * e from inv_mul_cancel_right _ _]
  rw [← ht,hh,hh,hQ _ hg,ht]

omit [IrreducibleSpace X] in
theorem conjugate_stabilizer {A : Mat r} {C : polarizedFrames V.weight V.label (V.Q b)}
    (he : ∀ p, step V.label C.val p = (V.transportChange η).l.mulVec '' step V.label A p)
    (e : RationalChange r) :
    (V.transportChange η) * e * (V.transportChange η)⁻¹ ∈ flagStabilizer Γ C ↔
      e ∈ P.localGroup η Γ ∧ ∀ p, e.l.mulVec '' step V.label A p = step V.label A p := by
  let t := V.transportChange η
  have hg : e ∈ P.localGroup η Γ ↔ t * e * t⁻¹ ∈ Γ := by
    simpa only [inv_inv] using t⁻¹.mem_conjugateGroup Γ e
  have hm (g h : RationalChange r) (S : Set (Vec r)) :
      (g * h).l.mulVec '' S = g.l.mulVec '' (h.l.mulVec '' S) := g.comp_image h S
  have hs (p : ℤ) : step V.label C.val p = t.l.mulVec '' step V.label A p := he p
  have hv (p : ℤ) : (t * e * t⁻¹).l.mulVec '' step V.label C.val p = t.l.mulVec '' (e.l.mulVec '' step V.label A p) := by
    rw [hs,← hm,inv_mul_cancel_right,hm]
  constructor
  · intro h
    refine ⟨hg.mpr h.1,fun p => ?_⟩
    have ht := congrArg (t⁻¹.l.mulVec '' ·) ((hv p).symm.trans ((h.2 p).trans (hs p)))
    simpa only [← hm,inv_mul_cancel_left,inv_mul_cancel,one_step_image] using ht
  rintro ⟨h,h'⟩
  exact ⟨hg.mp h,fun p => (hv p).trans ((congrArg (t.l.mulVec '' ·) (h' p)).trans (hs p).symm)⟩

omit [IrreducibleSpace X] in
theorem mark_conjugate (e : RationalChange r) (z : Vec k) :
    (V.transportChange η * e * (V.transportChange η)⁻¹).l * P.mark η z =
      P.mark η z * (action P.N (-z) * e.l * action P.N z) := by
  let t := V.transportChange η
  have he : (t * e * t⁻¹).l * t.l = t.l * e.l := by
    rw [← RationalChange.mul_l,inv_mul_cancel_right,RationalChange.mul_l]
  have hh : action P.N z * action P.N (-z) = 1 := by rw [← action_add P.logs.commute,add_neg_cancel,action_zero]
  unfold mark
  rw [← mul_assoc,he,← mul_assoc,← mul_assoc,mul_assoc t.l (action P.N z),hh,mul_one]

end
end ZilberPink.Coordinates.Variation.PowerCusp
