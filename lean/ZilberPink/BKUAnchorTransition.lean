import ZilberPink.BKUAnchorNormTransport
import ZilberPink.SPModelObj

/-!
# Changing markings on a graph of torus representations
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

open Matrix FixedPart
variable {t x y z : B.X} (ht : t ∈ V.patch y) (hx : x ∈ V.patch z)

private theorem torus_step (v : Vec r) (b : ℂ) :
    let e := V.transition (V.covers t) ht
    e.l.mulVec ((torusOperator V.weight V.label (V.H y t) b).mulVec v) =
      (torusOperator V.weight V.label (V.H t t) b).mulVec (e.l.mulVec v) := by
  let e := V.transition (V.covers t) ht
  have hB := V.polarized y t ht
  have hC := V.polarized t t (V.covers t)
  have he : ∀ q, e.l.mulVec '' piece V.label (V.H y t) q = piece V.label (V.H t t) q :=
    V.compatibility t y t (V.covers t) ht
  have hh : e.l.map (starRingEnd ℂ) = e.l := by
    ext k l
    obtain ⟨q,hq⟩ := e.l_rat k l
    simp [←hq]
  dsimp only
  rw [mulVec_mulVec,mulVec_mulVec,intertwine_torusOperator hB hC hh (e.step_image hB.basis hC.basis he)]

/-- A graph of the intertwiner on a rational subspace for the two
marked tori. Only the source must contain the designated vector. -/
def AnchorGraph (y t z x : B.X) (u : Vec r) : Prop :=
  ∃ (R : Submodule ℂ (Vec r)) (e : RationalChange r),
    (∀ (σ : ℂ ≃+* ℂ) v, v ∈ R → σ ∘ v ∈ R) ∧ u ∈ R ∧
    ∀ v ∈ R, ∀ b : ℂ, (torusOperator V.weight V.label (V.H y t) b).mulVec v ∈ R ∧
      e.l.mulVec ((torusOperator V.weight V.label (V.H y t) b).mulVec v) =
        (torusOperator V.weight V.label (V.H z x) b).mulVec (e.l.mulVec v)

include ht hx in
theorem anchorGraph_remark {u : Vec r}
    (h : V.AnchorGraph t t x x ((V.transition (V.covers t) ht).l.mulVec u)) : V.AnchorGraph y t z x u := by
  obtain ⟨R,e,hr,hu,he⟩ := h
  let L := V.transition (V.covers t) ht
  let K := V.transition (V.covers x) hx
  let f := K⁻¹ * e * L
  have hf (v : Vec r) : K.l.mulVec (f.l.mulVec v) = e.l.mulVec (L.l.mulVec v) := by
    rw [mulVec_mulVec,mulVec_mulVec,←RationalChange.mul_l,←RationalChange.mul_l,
      show K * f = e * L by simp [f,←mul_assoc]]
  refine ⟨R.comap L.l.mulVecLin,f,?_,hu,?_⟩
  · intro σ v hv
    change L.l.mulVec (σ ∘ v) ∈ R
    have hs : L.l.mulVec (σ ∘ v) = σ ∘ L.l.mulVec v := by
      ext j
      simp only [Function.comp_apply,mulVec,dotProduct,map_sum,map_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      obtain ⟨q,hq⟩ := L.l_rat j i
      rw [←hq,map_ratCast]
    rw [hs]
    exact hr σ _ hv
  intro v hv b
  obtain ⟨h₁,h₂⟩ := he (L.l.mulVec v) hv b
  constructor
  · change L.l.mulVec _ ∈ R
    rwa [V.torus_step ht]
  have hh : Injective K.l.mulVec := by
    intro a c h
    simpa only [mulVec_mulVec,K.vl,one_mulVec] using congrArg K.v.mulVec h
  apply hh
  rw [hf,V.torus_step ht,V.torus_step hx,hf,h₂]
end Variation

end
end ZilberPink.Coordinates
