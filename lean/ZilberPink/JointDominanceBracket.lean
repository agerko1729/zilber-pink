import ZilberPink.MultisectionMarking

/-!
# Bracket realization of a summand of the monodromy Lie algebra

For two polarized subsystems splitting the monodromy Lie algebra,
the ideals commute and each embeds in its own moving adjoint.
-/

namespace ZilberPink.Coordinates.Variation.Subsystem

open Set Function EndHodge
noncomputable section

variable {A : ModelObj} {r s t : ℕ} {V : Variation A.M r} {z : A.X}
    {E : IntegralEmbedding (r*r) s} {F : IntegralEmbedding (r*r) t}
    (D : (V.based A.smooth z).endomorphisms.Subsystem E)
    (B : (V.based A.smooth z).endomorphisms.Subsystem F)
    (h : E.space ⊔ F.space = V.monodromySpace z) (hd : Disjoint E.space F.space)

include D B h hd

theorem commutes_of_split {X Y : Mat r} (hx : X ∈ matrixSpace E.space) (hy : Y ∈ matrixSpace F.space) :
    Commute X Y := by
  have ha : pack X ∈ V.monodromySpace z := h.le (Submodule.mem_sup_left hx)
  have hb : pack Y ∈ V.monodromySpace z := h.le (Submodule.mem_sup_right hy)
  have hu := D.based_monodromy_bracket_mem (subspace_matrixSpace E.space).symm ((pack_mem_lieSubspace (V.rational_algebraicMonodromy z)).mp hb) hx
  have hv := B.based_monodromy_bracket_mem (subspace_matrixSpace F.space).symm ((pack_mem_lieSubspace (V.rational_algebraicMonodromy z)).mp ha) hy
  have ht : X * Y - Y * X ∈ matrixSpace E.space := by
    simpa only [neg_sub] using (matrixSpace E.space).neg_mem hu
  have hz := Submodule.disjoint_def.mp hd (pack (X*Y-Y*X)) ht hv
  apply sub_eq_zero.mp
  rw [← unpack_pack (X*Y-Y*X),hz]
  rfl

theorem bracket_injective_of_split : Injective E.bracketMatrix.mulVec := by
  change Injective E.bracketMatrix.mulVecLin
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro v hv
  change E.bracketMatrix.mulVec v = 0 at hv
  rw [E.bracketMatrix_mulVec] at hv
  let X := E.basisMap v
  have hx : X ∈ matrixSpace E.space := IntegralEmbedding.basisMap_mem (subspace_matrixSpace E.space).symm v
  have hx' : X ∈ lie (V.algebraicMonodromy z) := (pack_mem_lieSubspace (V.rational_algebraicMonodromy z)).mp (h.le (Submodule.mem_sup_left hx))
  have hzero : E.ad X = 0 := (unpackEquiv s).symm.injective (hv.trans (map_zero _).symm)
  have hc : X ∈ V.monodromyCentralizer z := by
    intro Y hy
    have ht : pack Y ∈ E.space ⊔ F.space := h.ge ((pack_mem_lieSubspace (V.rational_algebraicMonodromy z)).mpr hy)
    obtain ⟨u,hu,w,hw,he⟩ := Submodule.mem_sup.mp ht
    have hu' : unpack u ∈ matrixSpace E.space := by change pack (unpack u) ∈ E.space; rwa [pack_unpack]
    have hw' : unpack w ∈ matrixSpace F.space := by change pack (unpack w) ∈ F.space; rwa [pack_unpack]
    have hl := IntegralEmbedding.commute_of_ad_eq_zero (subspace_matrixSpace E.space).symm
      (fun _ ha => D.based_monodromy_bracket_mem (subspace_matrixSpace E.space).symm hx' ha) hzero hu'
    have hr := D.commutes_of_split B h hd hx hw'
    have hh : unpack u + unpack w = Y := (congrArg unpack he).trans (unpack_pack Y)
    rw [← hh]
    exact (hl.add_right hr).symm
  have hz := Submodule.disjoint_def.mp (V.disjoint_monodromyCentralizer z A.smooth (A.M.fixedPart A.smooth)) X hx' hc
  exact E.basisMap_injective (hz.trans (map_zero _).symm)

theorem loopInclusion_of_split (M : D.variation.MonodromySplit A.smooth z) :
    M.moving.variation.LoopInclusion D.variation z := by
  let X := M.E.L * E.bracketMatrix
  let U := matrixSpace E.space
  have hE : E.space = subspace U := (subspace_matrixSpace E.space).symm
  have hu : U ≤ lieSpace (V.rational_algebraicMonodromy z) := fun _ ht =>
    (pack_mem_lieSubspace (V.rational_algebraicMonodromy z)).mp (h.le (Submodule.mem_sup_left ht))
  have hbr : ∀ T ∈ U, ∀ S ∈ U, T*S-S*T ∈ U := fun _ ht _ hs => D.based_monodromy_bracket_mem hE (hu ht) hs
  have he : M.E.A * X = E.bracketMatrix := by
    apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [show X = M.E.L * E.bracketMatrix from rfl,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec]
    apply M.E.project
    rw [M.monodromy,E.bracketMatrix_mulVec]
    apply (pack_mem_lieSubspace (D.variation.rational_algebraicMonodromy z)).mpr
    exact D.based_map_monodromy_lie_le hE ⟨_,hu (IntegralEmbedding.basisMap_mem hE v),rfl⟩
  refine ⟨X,fun u v hh => D.bracket_injective_of_split B h hd ?_,fun g => ?_⟩
  · simpa only [Matrix.mulVec_mulVec,he] using congrArg M.E.A.mulVec hh
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
  subst g
  let T := (D.variation.transportChange γ).l
  let S := (M.moving.variation.transportChange γ).l
  have h₁ : E.bracketMatrix * T = action T * E.bracketMatrix := by
    refine IntegralEmbedding.bracketMatrix_intertwine hE hbr ((V.based A.smooth z).transportChange γ).det_left_ne_zero
      (D.variation.transportChange γ).det_left_ne_zero ?_
    rw [← (V.based A.smooth z).end_transport]
    exact D.intertwine_transport γ
  have h₂ : M.E.A * S = action T * M.E.A := by
    have hh := M.moving.intertwine_transport γ
    rw [(D.variation.based A.smooth z).end_transport,D.variation.based_loop] at hh
    exact hh
  have hh : M.E.A * (S * X) = M.E.A * (X * T) := by
    rw [← Matrix.mul_assoc,h₂,Matrix.mul_assoc,he,← h₁,← Matrix.mul_assoc,he]
  change S * X = X * T
  simpa only [← Matrix.mul_assoc,M.E.LA,Matrix.one_mul] using congrArg (fun T => M.E.L * T) hh

end
end ZilberPink.Coordinates.Variation.Subsystem
