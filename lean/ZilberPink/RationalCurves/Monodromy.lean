import ZilberPink.BoundaryCount.Adjoint
import ZilberPink.SpinDimensionIdeals
import ZilberPink.PrimitiveMotionIdeal

/-!
# Passing unipotent generators to the moving adjoint

Unipotence is required only on generators of the actual loop
image. Images of the same loops generate the induced monodromy
groups, since their actions factor through the original image.
-/

namespace ZilberPink.Coordinates

open Matrix Set
noncomputable section

namespace EndHodge

/-- Conjugation minus the identity is the commutator with A-1
followed by right multiplication by the inverse. These commute. -/
theorem unipotent_action {r : ℕ} {A : Mat r} (hd : A.det ≠ 0) (h : IsNilpotent (A - 1)) :
    IsNilpotent (action A - 1) := by
  have he : ad (A - 1) = ad A := by
    unfold ad
    rw [show pair (A-1) 1 = pair A 1 - pair 1 1 from map_sub (pairLinear.flip 1) A 1,
      show pair 1 (A-1) = pair 1 A - pair 1 1 from map_sub (pairLinear 1) A 1]
    abel
  let B := pair 1 A⁻¹
  have hu := isUnit_iff_ne_zero.mpr hd
  have hl : ad A * B = action A - 1 := by
    simp only [ad,B,sub_mul,pair_mul,mul_one,nonsing_inv_mul A hu,pair_one,action]
  have hr : B * ad A = action A - 1 := by
    simp only [ad,B,mul_sub,pair_mul,mul_one,one_mul,mul_nonsing_inv A hu,pair_one,action]
  have hc : Commute (ad A) B := hl.trans hr.symm
  obtain ⟨n,hn⟩ := nilpotent_ad h
  refine ⟨n,?_⟩
  rw [←hl,hc.mul_pow,←he,hn,zero_mul]

end EndHodge

namespace Variation

variable {X : Type} [TopologicalSpace X] {d r s : ℕ} {M : ProjectiveModel X d}
    {V : Variation M r} {W : Variation M s} {z : X}

def UnipotentGenerators (V : Variation M r) (z : X) : Prop :=
  ∃ G : Set (RationalChange r), Subgroup.closure G = V.monodromyGroup z ∧
    ∀ g ∈ G, IsNilpotent (g.l - 1)

namespace UnipotentGenerators

private theorem induced (h : V.UnipotentGenerators z)
    (he : ∀ γ δ : Path (M.point z) (M.point z), V.transportChange γ = V.transportChange δ →
      W.transportChange γ = W.transportChange δ)
    (hn : ∀ γ : Path (M.point z) (M.point z), IsNilpotent ((V.transportChange γ).l - 1) →
      IsNilpotent ((W.transportChange γ).l - 1)) : W.UnipotentGenerators z := by
  obtain ⟨G,hg,hu⟩ := h
  let T := {b | ∃ γ : Path (M.point z) (M.point z), V.transportChange γ ∈ G ∧ W.transportChange γ = b}
  let H : Subgroup (RationalChange r) := {
    carrier := {a | ∃ γ : Path (M.point z) (M.point z),
      V.transportChange γ = a ∧ W.transportChange γ ∈ Subgroup.closure T}
    one_mem' := ⟨.refl _,V.transportChange_refl _,by simp⟩
    mul_mem' := by
      rintro _ _ ⟨γ,rfl,hγ⟩ ⟨δ,rfl,hδ⟩
      exact ⟨δ.trans γ,V.transportChange_trans_mul δ γ,by
        rw [W.transportChange_trans_mul]; exact (Subgroup.closure T).mul_mem hγ hδ⟩
    inv_mem' := by
      rintro _ ⟨γ,rfl,hγ⟩
      exact ⟨γ.symm,V.transportChange_symm γ,by
        rw [W.transportChange_symm]; exact (Subgroup.closure T).inv_mem hγ⟩ }
  have hh : V.monodromyGroup z ≤ H := by
    rw [←hg]
    apply (Subgroup.closure_le _).mpr
    intro a ha
    obtain ⟨γ,rfl⟩ : a ∈ V.monodromyGroup z := hg ▸ Subgroup.subset_closure ha
    exact ⟨γ,rfl,Subgroup.subset_closure ⟨γ,ha,rfl⟩⟩
  refine ⟨T,le_antisymm ((Subgroup.closure_le _).mpr ?_) ?_,?_⟩
  · rintro _ ⟨γ,_,rfl⟩
    exact ⟨γ,rfl⟩
  · rintro _ ⟨γ,rfl⟩
    obtain ⟨δ,hδ,hδ'⟩ := hh (show V.transportChange γ ∈ V.monodromyGroup z from ⟨γ,rfl⟩)
    rwa [he δ γ hδ] at hδ'
  rintro _ ⟨γ,hγ,rfl⟩
  exact hn γ (hu _ hγ)

theorem endomorphisms (h : V.UnipotentGenerators z) : V.endomorphisms.UnipotentGenerators z := by
  apply h.induced
  · intro γ δ he
    apply RationalChange.eq_of_left_eq
    rw [V.end_transport,V.end_transport,he]
  intro γ hn
  rw [V.end_transport]
  exact EndHodge.unipotent_action (V.transportChange γ).det_left_ne_zero hn

theorem of_injective {A : Matrix (Fin r) (Fin s) ℂ} (h : V.UnipotentGenerators z) (hi : Function.Injective A.mulVec)
    (he : ∀ γ : Path (M.point z) (M.point z),
      A * (W.transportChange γ).l = (V.transportChange γ).l * A) : W.UnipotentGenerators z := by
  have cancel {B C : Mat s} (hc : A * B = A * C) : B = C := by
    refine ext_iff_mulVec.mpr fun v => hi ?_
    rw [mulVec_mulVec,mulVec_mulVec,hc]
  apply h.induced
  · intro γ δ hh
    apply RationalChange.eq_of_left_eq
    apply cancel
    rw [he γ,he δ,hh]
  rintro γ ⟨k,hk⟩
  let B := (W.transportChange γ).l - 1
  let C := (V.transportChange γ).l - 1
  have eqv : A * B = C * A := by simp only [B,C,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,he]
  have hp (j : ℕ) : A * B^j = C^j * A := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ,←Matrix.mul_assoc,ih,Matrix.mul_assoc,eqv,←Matrix.mul_assoc,pow_succ]
  change C^k = 0 at hk
  exact ⟨k,cancel (by rw [hp,hk,Matrix.zero_mul,Matrix.mul_zero])⟩

theorem subsystem {E : IntegralEmbedding r s} (h : V.UnipotentGenerators z) (D : V.Subsystem E) :
    D.variation.UnipotentGenerators z :=
  h.of_injective E.injective (fun γ => D.intertwine_transport γ)

theorem moving [IrreducibleSpace X] {hs : M.Smooth} (h : V.UnipotentGenerators z)
    (D : V.MonodromySplit hs z) : D.moving.variation.UnipotentGenerators z := by
  have hb : (V.based hs z).UnipotentGenerators z := by simpa only [UnipotentGenerators,based_monodromyGroup] using h
  exact hb.endomorphisms.subsystem D.moving

end UnipotentGenerators
end Variation
end
end ZilberPink.Coordinates

/-!
# Unipotent monodromy fixes the simple ideals

The exponential of the nilpotent logarithm preserves the bracket
at integer times and hence at every complex time by polynomiality.
Its image is connected, so it cannot permute the simple ideals.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Matrix Set HodgeMinors
open scoped Matrix.Norms.Elementwise
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {m r : ℕ}
    {M : ProjectiveModel X m} {V : Variation M r} {hs : M.Smooth} {z : X}
    (D : V.MonodromySplit hs z) (J : LieIdeal ℂ (D.movingLie ℂ))

private theorem bracket_iff (T : Mat D.s) :
    D.E.PreservesBracket T ↔ PlaneVariation.Operation.Preserves (D.E.adjointMap ℂ) T := by
  simp only [IntegralEmbedding.PreservesBracket,PlaneVariation.Operation.Preserves,
    ext_iff_mulVec,←mulVec_mulVec,D.E.adjoint_mulVec,eq_comm]

theorem preserves_ideal_of_unipotent_generators (hj : IsAtom J)
    (h : D.moving.variation.UnipotentGenerators z) :
    ∀ g ∈ D.moving.variation.monodromyGroup z,
      MapsTo g.l.mulVec (D.idealCoordinates J) (D.idealCoordinates J) := by
  obtain ⟨G,hG,hu⟩ := h
  let P := fun g : RationalChange D.s => MapsTo g.l.mulVec (D.idealCoordinates J) (D.idealCoordinates J)
  have step (g : RationalChange D.s) (hg : g ∈ G) : P g ∧ P g⁻¹ := by
    have hg' := hG ▸ Subgroup.subset_closure hg
    obtain ⟨T,hT⟩ := Residue.exists_data (T:=g.l) Nat.zero_lt_one (by simpa using hu g hg)
    have e : phase T.N 1 = g.l := by simp [phase,T.pow_exp,hT]
    have e' : phase T.N (-1) = (g⁻¹).l := by
      have hh := congrArg (fun A : Mat D.s => A*(g⁻¹).l) (phase_neg_mul T.N 1)
      simpa only [e,mul_assoc,←RationalChange.mul_l,mul_inv_cancel,RationalChange.one_l,
        one_mul,mul_one] using hh
    have hb : D.E.PreservesBracket g.l := by
      obtain ⟨γ,rfl⟩ := hg'
      exact D.transport_preserves_bracket γ
    have ht : range (phase T.N) ⊆ D.E.bracketGroup := by
      rintro _ ⟨u,rfl⟩
      exact ⟨phase_det _ _,(bracket_iff D _).mpr (((bracket_iff D _).mp hb).nilphase T u)⟩

    have hc : Continuous (phase T.N) := continuous_iff_continuousAt.mpr fun u =>
      (phase_analytic T.nilp u).continuousAt
    have ht' {U : Mat D.s} (hU : U ∈ range (phase T.N)) :=
      Fuchsian.FrickeIdeal.preserves_on_connected D J hj (isPreconnected_range hc) ht
        ⟨0,by simp [phase]⟩ hU
    exact ⟨ht' ⟨1,e⟩,ht' ⟨-1,e'⟩⟩
  have mul (a b : RationalChange D.s) (ha : P a) (hb : P b) : P (a*b) := by
    intro v hv
    rw [RationalChange.mul_l,←mulVec_mulVec]
    exact ha (hb hv)
  intro g hg
  rw [←hG] at hg
  refine Subgroup.closure_induction_right (p:=fun a _ => P a) ?_
    (fun a _ b hb ha => mul a b ha (step b hb).1)
    (fun a _ b hb ha => mul a b⁻¹ ha (step b hb).2) hg
  intro v hv
  rwa [RationalChange.one_l,one_mulVec]

end
end ZilberPink.Coordinates.Variation.MonodromySplit

/-!
# Integral subvariations in the moving adjoint

A rational loop-invariant subspace of the monodromy Lie algebra
is preserved by the generic Hodge group. This gives a subsystem
of the based endomorphism variation in one integral embedding.
Restricting to the moving adjoint retains these coordinates.
-/

namespace ZilberPink.Coordinates.Variation

open Matrix Set EndHodge
noncomputable section

variable {S : ModelObj} {r s t : ℕ} {V : Variation S.M r} {z : S.X}

private theorem restrict_subsystem {E : IntegralEmbedding r s} {F : IntegralEmbedding s t}
    (D : V.Subsystem E) (H : V.Subsystem (E.comp F)) : Nonempty (D.variation.Subsystem F) := by
  refine ⟨⟨rfl,H.label,H.H,H.basis,?_,?_⟩⟩
  · intro i x hi u hu
    have hh := H.compatible i x hi u hu
    rw [IntegralEmbedding.comp_A,Matrix.mul_assoc,←Matrix.mul_assoc _ E.A,←D.compatible i x hi u hu,Matrix.mul_assoc] at hh
    simpa only [←Matrix.mul_assoc,E.LA,Matrix.one_mul] using congrArg (fun T => E.L * T) hh
  intro i j x hi hj v hv
  have hm := H.invariant i j x hi hj
  rw [E.space_comp F] at hm
  obtain ⟨w,hw,he⟩ := hm (show E.A.mulVec v ∈ F.space.map E.A.mulVecLin from ⟨v,hv,rfl⟩)
  have he' : E.A.mulVec w = E.A.mulVec ((D.variation.transition hi hj).l.mulVec v) := by
    change E.A.mulVec w = E.A.mulVec (((D.change i j x).map (Int.castRingHom ℂ)).mulVec v)
    rw [mulVec_mulVec,D.intertwine_change hi hj,←mulVec_mulVec]
    exact he
  exact E.injective he' ▸ hw

/-- No simplicity assumption is needed for restriction to a rational,
monodromy-invariant space in the moving adjoint. -/
theorem MonodromySplit.moving_subsystem (D : V.MonodromySplit S.smooth z) (F : IntegralEmbedding D.s t)
    (hm : ∀ g ∈ D.moving.variation.monodromyGroup z, MapsTo g.l.mulVec F.space F.space) :
    Nonempty (D.moving.variation.Subsystem F) := by
  let K := D.E.comp F
  let U := matrixSpace K.space
  have he : K.space = subspace U := (subspace_matrixSpace K.space).symm
  have hr := IntegralEmbedding.rational_matrixSpace he
  have hl : U ≤ lieSpace (V.rational_algebraicMonodromy z) := by
    intro T hT
    have hv := D.E.space_comp_le F (show pack T ∈ K.space from hT)
    rw [D.monodromy] at hv
    exact (pack_mem_lieSubspace _).mp hv
  have hG : V.algebraicMonodromy z ⊆ normalizer U := by
    apply matrixClosure_le _ (rational_normalizer hr)
    rintro g ⟨γ,rfl⟩
    refine ⟨(V.transportChange γ).det_left_ne_zero,fun T hT => ?_⟩
    rw [Matrix.inv_eq_right_inv (V.transportChange γ).lv]
    change (V.transportChange γ).act T ∈ U
    have hv : pack T ∈ F.space.map D.E.A.mulVecLin := by
      rw [←D.E.space_comp F]
      exact hT
    obtain ⟨v,hv,hv'⟩ := hv
    change D.E.A.mulVec v = pack T at hv'
    have hh := D.moving.end_transport γ v
    rw [V.based_loop,hv',unpack_pack] at hh
    rw [←hh]
    change D.E.A.mulVec _ ∈ subspace U
    rw [←he,show K = _ from rfl,D.E.space_comp F]
    exact ⟨_,hm _ ⟨γ,rfl⟩ hv,rfl⟩
  obtain ⟨_,hg,_⟩ := (V.exists_matrixSubsystem_iff S.smooth z U).mp
    (V.exists_invariantSubsystem (A:=S) z hr hl hG)
  have ht (T : Mat r) (hT : T ∈ normalizer U) : MapsTo (action T).mulVec K.space K.space := by
    rw [he]
    intro v hv
    change unpack ((pair T T⁻¹).mulVec v) ∈ U
    rw [unpack_mulVec]
    exact hT.2 _ hv
  obtain ⟨H⟩ := V.nonempty_endSubsystem S.smooth z K (fun _ h => ht _ (hg h))
    (fun _ h => ht _ (hG (mem_matrixClosure _ h)))
  exact restrict_subsystem (S:=S) D.moving H

end
end ZilberPink.Coordinates.Variation

namespace ZilberPink.Fuchsian.SpinSquare.Dimension

open Set Coordinates
noncomputable section

theorem ideal_subsystem {S : ModelObj} {r : ℕ} {V : Variation S.M r} {z : S.X}
    (D : V.MonodromySplit S.smooth z) (J : LieIdeal ℂ (D.movingLie ℂ))
    (h : TernaryIdeals D) (hJ : IsAtom J)
    (hm : ∀ g ∈ D.moving.variation.monodromyGroup z, MapsTo g.l.mulVec (D.idealCoordinates J) (D.idealCoordinates J)) :
    ∃ E : IntegralEmbedding D.s 3, E.space = D.idealCoordinates J ∧ Nonempty (D.moving.variation.Subsystem E) := by
  obtain ⟨hd,hr⟩ := h J hJ
  obtain ⟨t,A,L,hL,he⟩ := exists_integral_embedding (D.idealCoordinates J) hr
  let E : IntegralEmbedding D.s t := ⟨A,L,hL⟩
  change E.space = D.idealCoordinates J at he
  have ht : t = 3 := by rw [←E.finrank_space,he,hd]
  subst t
  exact ⟨E,he,D.moving_subsystem E (he.symm ▸ hm)⟩

end
end ZilberPink.Fuchsian.SpinSquare.Dimension
