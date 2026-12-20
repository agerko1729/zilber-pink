import ZilberPink.ComparisonLatticePaths
import ZilberPink.ComparisonLatticeFinite
import ZilberPink.PeriodSymmetryGroup

/-!
# Marked splittings across commensurable lattices

The integral isometry chosen for a subvariety can vary without a
bound on its entries. Finitely many corrections suffice to turn
it into a target isometry, retaining a torus match from a fixed
finite list between the resulting marked frames.
-/

namespace ZilberPink.Coordinates.Variation

open RationalChange PeriodSymmetry
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V W : Variation M r} {z : X} {e : RationalChange r} {c : ℂ} {Z : Subvariety X}

private theorem GenericMark.scales (s : V.GenericMark z Z) : s.e.ScalesPairing (V.Q s.x) (V.Q z) 1 :=
  scalesPairing_one s.isometry

private theorem GenericMark.relative (s : V.GenericMark z Z) (γ : Path (M.point s.x) (M.point z)) :
    s.e * (V.transportChange γ)⁻¹ ∈ (rational_GL (r:=r)).integralPoints ⊓ isometries (V.Q z) := by
  have hi := V.transportChange_integral γ
  refine ⟨⟨integral_comp s.integral ⟨hi.2,hi.1⟩,det_left_ne_zero _⟩,fun v u => ?_⟩
  simpa only [inv_one,one_mul] using (s.scales.mul ((V.scalesPairing_transport γ).inv one_ne_zero)) v u

omit [IrreducibleSpace X] in
private theorem PathIsogeny.conjugate_isometry (h : V.PathIsogeny W z e c)
    {f : RationalChange r} (hf : f ∈ isometries (V.Q z)) : e*f*e⁻¹ ∈ isometries (W.Q z) := by
  intro v u
  have h₁ : f.ScalesPairing (V.Q z) (V.Q z) 1 := scalesPairing_one hf
  simpa only [mul_one,mul_inv_cancel₀ h.nonzero,one_mul] using ((h.scale.mul h₁).mul h.inv.scale) v u

theorem PathIsogeny.finite_mark_changes (h : V.PathIsogeny W z e c) :
    ∃ S : Finset (RationalChange r), ∀ (Z : Subvariety X) (s : V.GenericMark z Z),
      ∃ (t : W.GenericMark z Z), t.x = s.x ∧ ∃ f ∈ S,
        f.TorusMatch V.weight V.label s.frame W.weight W.label t.frame := by
  classical
  letI := M.pathConnected_points
  let H := (rational_GL (r:=r)).integralPoints ⊓ isometries (V.Q z)
  obtain ⟨S,hS⟩ := e.exists_finite_corrections H (fun _ hg => hg.1.1)
  refine ⟨S.image (e * ·),fun Z s => ?_⟩
  let γ := PathConnectedSpace.somePath (M.point s.x) (M.point z)
  let g := s.e * (V.transportChange γ)⁻¹
  have hg : g ∈ H := s.relative γ
  obtain ⟨f,hf,hfH,hi⟩ := hS _ hg
  let d := e*(f*g)*e⁻¹
  have hd : d ∈ isometries (W.Q z) := h.conjugate_isometry (H.mul_mem hfH hg).2
  let b := d * W.transportChange γ
  have hb (v u : Vec r) : pairing (W.Q z) (b.l.mulVec v) (b.l.mulVec u) = pairing (W.Q s.x) v u := by
    rw [show b.l = d.l * (W.transportChange γ).l from rfl,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    exact (hd _ _).trans (W.transportChange_isometry γ v u)
  have hm := (h.dim_eq s.x).symm.trans (s.generic.trans (h.group_rank_eq Z))
  let t : W.GenericMark z Z := ⟨s.x,s.mem,hm,b,integral_comp hi (W.transportChange_integral γ),hb⟩
  refine ⟨t,rfl,e*f,Finset.mem_image.mpr ⟨f,hf,rfl⟩,?_⟩
  have hv := s.e.torusMatch_mul V.weight V.label (V.polarized _ _ (V.covers s.x)).basis
  have hw := b.torusMatch_mul W.weight W.label (W.polarized _ _ (W.covers s.x)).basis
  have he : b * ((W.transportChange γ)⁻¹ * e * V.transportChange γ) * s.e⁻¹ = e*f := by
    simp only [b,d,g,mul_assoc,mul_inv_cancel_left,inv_mul_cancel_left,mul_inv_cancel,mul_one]
  rw [← he]
  exact (hw.mul (h.along γ).2).mul hv.inv

end
end ZilberPink.Coordinates.Variation
