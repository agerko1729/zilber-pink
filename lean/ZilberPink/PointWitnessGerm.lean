import ZilberPink.PointSeparatorEquations
import ZilberPink.MRBased
import ZilberPink.ComparisonAdjointMarking

/-!
# A tensor that ceases to be Hodge nearby

In a fixed flat marking the integral tensor has a single total
weight. Balance on a neighborhood is equivalent to invariance
of its line under the generic group in that marking.
-/

namespace ZilberPink.Coordinates.PointWitness

open Set Tensor PointSeparator Module
noncomputable section
variable {r m k : ℕ} {v : Word r m k → ℂ}

theorem stabilizer_change (e : RationalChange r) (T : Mat r) :
    e.act T ∈ stabilizer ((rho m k e.l).mulVec v) ↔ T ∈ stabilizer v := by
  have he : (rho m k (e.act T)).mulVec ((rho m k e.l).mulVec v) =
      (rho m k e.l).mulVec ((rho m k T).mulVec v) := by
    rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,← rho_mul,← rho_mul,RationalChange.act,mul_assoc,e.vl,mul_one]
  have hi : Function.Injective (rho m k e.l).mulVec := by
    apply Function.LeftInverse.injective (g:=(rho m k e.v).mulVec)
    intro u
    rw [Matrix.mulVec_mulVec,← rho_mul,e.vl,rho_one,Matrix.one_mulVec]
  simp only [stabilizer,mem_setOf_eq,e.det_act,he,← Matrix.mulVec_smul,hi.eq_iff]

variable {S : ModelObj} (V : Variation S.M r) (x : S.X)

theorem generic_iff (hi : IntegralVec v) (hn : v ≠ 0) {p : ℤ} (hp : HomogeneousWeight V.weight p v) :
    V.genericGroup x ⊆ stabilizer v ↔ S.M.Near x (fun y => Balanced V.weight V.label (V.H x y) v) := by
  let hG := rational_stabilizer hi hn
  constructor
  · intro h
    let W := V.based S.smooth x
    apply (W.openPatch x x (W.covers x)).mono
    intro y hy
    have he : W.H x y = V.H x y := by
      change (V.based S.smooth x).H x y = _
      rw [V.based_H,V.referenceTransport_self]
      exact one_mul _
    have hB := V.polarized x y (V.connectedPatch_subset x hy)
    apply (detector hi hn).balanced_of_torus hB
    rw [hodgeTorus_eq_range _ _ _ hB.basis]
    rintro _ ⟨⟨z,hz⟩,rfl⟩
    have ht := V.based_torus_mem S.smooth x hy hz
    change torusOperator V.weight V.label (W.H x y) z ∈ V.genericGroup x at ht
    rw [he] at ht
    exact h ht
  intro h
  apply V.genericGroup_subset_of_germ S.smooth
  refine (h.and (V.openPatch x x (V.covers x))).mono fun y hy _ => ⟨hy.2,?_⟩
  exact pointGroup_le _ _ _ hG ((torus_iff (V.polarized x y hy.2) hi hn).mpr ⟨p,hi,hy.1,hp⟩)

theorem generic_dimension (hG : RationalGroup (stabilizer v)) (h : V.genericGroup x ⊆ stabilizer v) :
    V.data.g (whole S.X) ≤ finrank ℂ (lieSpace hG) := by
  obtain ⟨y,_,hy⟩ := (V.group_isGreatest (whole S.X)).1
  letI := S.M.pathConnected_points
  let γ := PathConnectedSpace.somePath (S.M.point y) (S.M.point x)
  have hh : y ∈ V.transported x (stabilizer v) :=
    ⟨y,V.covers y,V.transportChange γ,V.transportChange_integral γ,V.transportChange_isometry γ,
      fun T hT => h ⟨y,γ,T,hT,rfl⟩⟩
  exact hy.symm.le.trans (V.transported_rank hG hh)

/-- The vector has nonzero Hodge weight components somewhere in
every classical neighborhood, in the same local flat marking. -/
def HasWitness (H : ℝ) : Prop :=
  ∃ (m k : ℕ) (p : ℤ) (v : Word r m k → ℂ), (m,k) ∈ V.detectorFormats ∧
    v ∈ hodgeVectors V.weight V.label (V.H x x) m k p ∧ v ≠ 0 ∧
    ¬ S.M.Near x (fun y => Balanced V.weight V.label (V.H x y) v) ∧ (pair m k (V.Q x) v v).re ≤ H

theorem of_separator {H : ℝ} (h : HasSeparator V (whole S.X) H x) : HasWitness V x H := by
  obtain ⟨m,k,p,v,hf,hv,hn,hd,hb⟩ := (separator_iff_hodgeVector _ _ _ _).mp h
  refine ⟨m,k,p,v,hf,hv,hn,fun he => ?_,hb⟩
  have hh := generic_dimension V x (rational_stabilizer hv.1 hn) ((generic_iff V x hv.1 hn hv.2.2).mpr he)
  rw [← directions_eq _ (detector hv.1 hn)] at hh
  exact hd.not_ge hh

end
end ZilberPink.Coordinates.PointWitness
