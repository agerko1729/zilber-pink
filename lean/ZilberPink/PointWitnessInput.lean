import ZilberPink.PointWitnessDense
import ZilberPink.SmoothPiece

/-!
# Changing Hodge type along a possibly singular input

The test uses the original marking at the point. The tensor
must fail to be balanced arbitrarily close on the input.
Only the proof of nondensity passes to a smooth dense open.
-/

namespace ZilberPink.Coordinates.PointWitness

open Set Tensor PointSeparator
noncomputable section
variable {S : ModelObj} {r : ℕ} (V : Variation S.M r) (Y : Subvariety S.X)

def HasExtraIn (F : Finset (ℕ × ℕ)) (H : ℝ) (x : S.X) : Prop :=
  ∃ (m k : ℕ) (p : ℤ) (v : Word r m k → ℂ), (m,k) ∈ F ∧
    v ∈ hodgeVectors V.weight V.label (V.H x x) m k p ∧ v ≠ 0 ∧
    ¬ S.M.Near x (fun y => y ∈ (Y : Set S.X) → Balanced V.weight V.label (V.H x y) v) ∧
    (pair m k (V.Q x) v v).re ≤ H

theorem extra_of_separator {H : ℝ} {x : S.X} (hx : x ∈ (Y : Set S.X)) (h : HasSeparator V Y H x) :
    HasExtraIn V Y V.detectorFormats H x := by
  obtain ⟨m,k,p,v,hf,hv,hn,hd,hb⟩ := (separator_iff_hodgeVector _ _ _ _).mp h
  refine ⟨m,k,p,v,hf,hv,hn,fun he => ?_,hb⟩
  obtain ⟨y,hy,⟨hp,hv'⟩,hg,_⟩ := V.exists_maxima_near S.smooth hx ((V.openPatch x x (V.covers x)).and he)
  let G := rational_stabilizer hv.1 hn
  have ht : hodgeTorus V.weight V.label (V.H x y) ⊆ stabilizer v :=
    (torus_iff (V.polarized x y hp) hv.1 hn).mpr ⟨p,hv.1,hv' hy,hv.2.2⟩
  have hh := V.transported_rank G (V.mem_transported hp (pointGroup_le _ _ _ G ht))
  rw [hg,← directions_eq G (detector hv.1 hn)] at hh
  exact hd.not_ge hh

private theorem near_of_piece {U : Set S.X} (ho : IsOpen U) {x : ↥(U ∩ (Y : Set S.X))}
    {P : S.X → Prop} (h : (S.M.onOpenClosed ho Y.isClosed).Near x (fun y => P y.val)) :
    S.M.Near x.val (fun y => y ∈ (Y : Set S.X) → P y) := by
  obtain ⟨j,hj,T,hT,ht⟩ := h
  have hp : S.M.Near x.val (fun y => y ∈ U → y ∈ (Y : Set S.X) → P y) :=
    ⟨j,hj,T,hT,fun y h₁ h₂ h₃ h₄ => ht ⟨y,h₃,h₄⟩ h₁ h₂⟩
  exact (hp.and (S.M.near_of_isOpen ho x.property.1)).mono fun _ hy => hy.1 hy.2

theorem nonDenseIn (F : Finset (ℕ × ℕ)) (H : ℝ) :
    ∃ D : Set S.X, IsClosed D ∧ ¬(Y : Set S.X) ⊆ D ∧ ∀ x ∈ (Y : Set S.X), HasExtraIn V Y F H x → x ∈ D := by
  let U := S.M.goodCoordinates Y (Order.height Y).toNat
  have ho : IsOpen U := S.M.isOpen_goodCoordinates _ _
  letI := Subtype.irreducibleSpace (SmoothPiece.irreducible_open ho (S.M.exists_goodCoordinates Y))
  let B : ModelObj := ⟨_,S.n,S.M.onOpenClosed ho Y.isClosed,
    (S.M.smooth_on_goodCoordinates ho inter_subset_left).smooth⟩
  let f : B.X → S.X := Subtype.val
  have hf : B.M.RegularInCharts S.M f := (S.M.sameCoordinates_onOpenClosed ho Y.isClosed).regular
  let W := V.pullback hf
  obtain ⟨D,hD,hn,he⟩ := nonDense (S:=B) W F H
  obtain ⟨A,hA,ha⟩ := (show Topology.IsEmbedding f from .subtypeVal).isInducing.isClosed_iff.mp hD
  refine ⟨Uᶜ ∪ A,ho.isClosed_compl.union hA,?_,?_⟩
  · intro hh
    apply hn
    refine eq_univ_of_forall fun y => ?_
    rw [← ha]
    exact (hh y.property.2).resolve_left (not_not.mpr y.property.1)
  intro x hx hv
  by_cases hu : x ∈ U
  · let y : B.X := ⟨x,hu,hx⟩
    have hv' : HasExtra (S:=B) W F y H := by
      obtain ⟨m,k,p,v,ht,hv,hv',hn',hb⟩ := hv
      exact ⟨m,k,p,v,ht,hv,hv',fun hh => hn' (near_of_piece Y ho (x:=y)
        (P:=fun z => Balanced V.weight V.label (V.H x z) v) hh),hb⟩
    exact Or.inr (show y ∈ f ⁻¹' A from ha.symm ▸ he y hv')
  exact Or.inl hu

end
end ZilberPink.Coordinates.PointWitness
