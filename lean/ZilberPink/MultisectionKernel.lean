import ZilberPink.MultisectionAdjoint
import ZilberPink.MUCenter
import ZilberPink.MAOrbit
import ZilberPink.AANLoopChange

/-!
# Finite monodromy on a normal subgroup

The moving adjoint kills a normal subgroup precisely
when its image on the original lattice is finite.
-/

namespace ZilberPink.Coordinates.Variation

open Set Function
noncomputable section

variable {A : ModelObj} {r : ℕ} (V : Variation A.M r) (z : A.X)

theorem loopChange_left (g : A.M.Loops z) : (V.loopChange z g).l = V.piMatrices (A.M.point z) g := by
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
  subst g
  rfl

theorem finite_centralizing_subgroup (Γ : Subgroup (RationalChange r)) (hl : Γ ≤ V.monodromyGroup z)
    (hc : ∀ e ∈ Γ, e.l ∈ V.monodromyCentralizer z) : (Γ : Set (RationalChange r)).Finite := by
  let H := rational_matrixClosure Γ
  have hle : matrixClosure Γ ⊆ V.algebraicMonodromy z :=
    matrixClosure_le _ (V.rational_algebraicMonodromy z) (fun _ he => mem_matrixClosure _ (hl he))
  have hcent : matrixClosure Γ ⊆ V.monodromyCentralizer z := by
    intro T hT
    have ht := MatrixWords.affine_mem_span hT.2
    exact Submodule.span_le.mpr (image_subset_iff.mpr hc) ht
  have hz (X : Mat r) (hx : X ∈ lie (matrixClosure Γ)) : X = 0 :=
    Submodule.disjoint_def.mp (V.disjoint_monodromyCentralizer z A.smooth (A.M.fixedPart A.smooth)) X
      (lieSpace_mono H (V.rational_algebraicMonodromy z) hle hx) (lie_subset_submodule hcent hx)
  have hf : (id '' matrixClosure Γ).Finite := H.finite_image_of_exp fun _ _ X hx => by simp [hz X hx]
  rw [image_id] at hf
  have hi : Injective (RationalChange.l : RationalChange r → Mat r) := fun _ _ h => RationalChange.eq_of_left_eq h
  exact (hf.preimage hi.injOn).subset fun _ he => mem_matrixClosure Γ he

variable {V z} (E : V.MonodromySplit A.smooth z)

theorem MonodromySplit.moving_kills_iff (g : A.M.Loops z) :
    E.moving.variation.piMatrices (A.M.point z) g = 1 ↔ V.piMatrices (A.M.point z) g ∈ V.monodromyCentralizer z := by
  let σ := V.piMatrices (A.M.point z)
  have hl : σ g * σ g⁻¹ = 1 := by rw [← map_mul,mul_inv_cancel,map_one]
  have hr : σ g⁻¹ * σ g = 1 := by rw [← map_mul,inv_mul_cancel,map_one]
  constructor
  · intro h T ht
    have hm : T ∈ E.E.basisMap.range := by rwa [IntegralEmbedding.basisMap_range E.monodromy]
    obtain ⟨v,rfl⟩ := hm
    have he := E.moving.basis_pi g v
    rw [h,Matrix.one_mulVec] at he
    change E.E.basisMap v * σ g = σ g * E.E.basisMap v
    nth_rw 1 [he]
    rw [mul_assoc,hr,mul_one]
  intro h
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  apply E.E.basisMap_injective
  rw [Matrix.one_mulVec,E.moving.basis_pi,← (h _ (IntegralEmbedding.basisMap_mem E.monodromy v)).eq,mul_assoc,hl,mul_one]

theorem MonodromySplit.finite_on_normal_iff (K : Subgroup (A.M.Loops z)) [K.Normal] :
    (V.piMatrices (A.M.point z) '' (K : Set (A.M.Loops z))).Finite ↔
      ∀ g ∈ K, E.moving.variation.piMatrices (A.M.point z) g = 1 := by
  let σ := V.piMatrices (A.M.point z)
  constructor
  · intro h g hg
    apply (E.moving_kills_iff g).mpr
    apply (V.rational_algebraicMonodromy z).finite_conjugate_orbit_iff.mp
    let F := fun T : Mat r => T * σ g * T⁻¹
    let S := RationalChange.l '' (V.monodromyGroup z : Set (RationalChange r))
    have hd : ∀ T ∈ S, T.det ≠ 0 := by rintro _ ⟨e,_,rfl⟩; exact e.det_left_ne_zero
    have hr (i j) : FrameRegular (fun T => F T i j) :=
      FrameRegular.sum Finset.univ fun k => (FrameRegular.sum Finset.univ fun l =>
        (FrameRegular.entry i l).mul (FrameRegular.const (σ g l k))).mul (FrameRegular.inv_entry k j)
    have hf : (F '' S).Finite := by
      refine h.subset ?_
      rintro _ ⟨_,⟨_,⟨γ,rfl⟩,rfl⟩,rfl⟩
      let t := FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)
      refine ⟨t*g*t⁻¹,Subgroup.Normal.conj_mem (inferInstance : K.Normal) g hg t,?_⟩
      change σ (t*g*t⁻¹) = σ t * σ g * (σ t)⁻¹
      have hi : (σ t)⁻¹ = σ t⁻¹ := Matrix.inv_eq_right_inv (by rw [← map_mul,mul_inv_cancel,map_one])
      rw [map_mul,map_mul,hi]
    change (F '' frameClosure S).Finite
    rwa [image_frameClosure_of_finite hd hr hf]
  intro h
  let Γ := K.map (V.loopChange z)
  have hl : Γ ≤ V.monodromyGroup z := by rw [← V.loopChange_top z]; exact Subgroup.map_mono le_top
  have hf : (Γ : Set (RationalChange r)).Finite := by
    apply V.finite_centralizing_subgroup z Γ hl
    rintro _ ⟨g,hg,rfl⟩
    rw [V.loopChange_left]
    exact (E.moving_kills_iff g).mp (h g hg)
  refine (hf.image RationalChange.l).subset ?_
  rintro _ ⟨g,hg,rfl⟩
  exact ⟨_,⟨g,hg,rfl⟩,V.loopChange_left z g⟩

end
end ZilberPink.Coordinates.Variation
