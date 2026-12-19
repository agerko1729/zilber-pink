import ZilberPink.MultisectionRealization
import ZilberPink.MultisectionKernel
import ZilberPink.MVPullback

/-!
# Changing the center of a loop comparison

The moving adjoints in different reference markings
come from the same monodromy Lie algebra along paths.
-/

namespace ZilberPink.Coordinates.Variation

open Set Function
noncomputable section

variable {A : ModelObj} {r s t : ℕ} (V : Variation A.M r) (W : Variation A.M s) (z : A.X)

def LoopInclusion : Prop :=
  ∃ X : Matrix (Fin r) (Fin s) ℂ, Injective X.mulVec ∧
    ∀ g, V.piMatrices (A.M.point z) g * X = X * W.piMatrices (A.M.point z) g

variable {V W z} {U : Variation A.M t}

private theorem injective_product {T : Matrix (Fin r) (Fin s) ℂ} {S : Matrix (Fin s) (Fin t) ℂ}
    (h : Injective T.mulVec) (h' : Injective S.mulVec) : Injective (T*S).mulVec :=
  fun _ _ he => h' (h (by simpa only [Matrix.mulVec_mulVec] using he))

theorem LoopInclusion.trans (h : V.LoopInclusion W z) (h' : W.LoopInclusion U z) : V.LoopInclusion U z := by
  obtain ⟨T,hi,hT⟩ := h
  obtain ⟨S,hj,hS⟩ := h'
  exact ⟨T*S,injective_product hi hj,fun g => by rw [← Matrix.mul_assoc,hT,Matrix.mul_assoc,hS,Matrix.mul_assoc]⟩

theorem LoopInclusion.change_point (h : V.LoopInclusion W z) (y : A.X) : V.LoopInclusion W y := by
  obtain ⟨X,hi,hX⟩ := h
  letI := A.M.pathConnected_points
  let δ := PathConnectedSpace.somePath (A.M.point y) (A.M.point z)
  let a := V.transportChange δ
  let b := W.transportChange δ
  refine ⟨a.v*X*b.l,injective_product (injective_product a.flatEquiv.symm.injective hi) b.flatEquiv.injective,fun g => ?_⟩
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
  subst g
  let p := δ.symm.trans (γ.trans δ)
  have ht : (V.transportChange p).l * X = X * (W.transportChange p).l :=
    hX (.fromPath (Path.Homotopic.Quotient.mk p))
  simp only [p,transportChange_trans_mul,transportChange_symm,RationalChange.mul_l,RationalChange.inv_l] at ht
  change (a.l * (V.transportChange γ).l * a.v) * X = X * (b.l * (W.transportChange γ).l * b.v) at ht
  have he := congrArg (fun T => a.v * T * b.l) ht
  simp only [← Matrix.mul_assoc,a.vl,Matrix.one_mul] at he
  change (V.transportChange γ).l * (a.v*X*b.l) = (a.v*X*b.l) * (W.transportChange γ).l
  simpa only [Matrix.mul_assoc,b.vl,Matrix.mul_one] using he

theorem LoopInclusion.loopMap (h : V.LoopInclusion W z) : ∃ F, V.LoopMap W z F :=
  let ⟨X,hi,hX⟩ := h
  V.exists_loopMap_of_injective W z X hi (fun γ => hX (.fromPath (Path.Homotopic.Quotient.mk γ)))

theorem MonodromySplit.loopInclusion_bracket (E : V.MonodromySplit A.smooth z)
    (D : E.moving.variation.MonodromySplit A.smooth z) : D.moving.variation.LoopInclusion E.moving.variation z := by
  refine ⟨E.movingBracket D z,(E.movingBracket_bijective D z).1,fun g => ?_⟩
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
  subst g
  exact (E.movingBracket_transport D γ).symm

theorem MonodromySplit.loopInclusion_change {x : A.X} (E : V.MonodromySplit A.smooth z)
    (D : V.MonodromySplit A.smooth x) : D.moving.variation.LoopInclusion E.moving.variation z := by
  let a := V.referenceTransport x z
  let P := (sandwich a.v a.l).comp D.E.basisMap
  refine E.exists_inclusion_of_adjoint D.moving.variation P ?_ (fun g v => ?_)
  · intro T ht
    obtain ⟨δ,hd⟩ := V.exists_referenceTransport x z
    have h : a.act T ∈ lieSpace (V.rational_algebraicMonodromy x) := by
      rw [show a = V.transportChange δ from hd.symm]
      exact (V.transportChange δ).maps_lie (V.transport_maps_algebraicMonodromy δ) ht
    have hh : a.act T ∈ D.E.basisMap.range := by rwa [IntegralEmbedding.basisMap_range D.monodromy]
    obtain ⟨v,hv⟩ := hh
    refine ⟨v,?_⟩
    change a.v * D.E.basisMap v * a.l = T
    rw [hv,RationalChange.act,← mul_assoc,← mul_assoc,a.vl,one_mul,mul_assoc,a.vl,mul_one]
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
  subst g
  have hu : (V.based A.smooth x).transportChange γ = a * V.transportChange γ * a⁻¹ := by
    rw [based,(V.originalLattice x).transportChange A.smooth]
    change (1*a) * V.transportChange γ * (1*a)⁻¹ = _
    rw [one_mul]
  change a.v * D.E.basisMap ((D.moving.variation.transportChange γ).l.mulVec v) * a.l =
    (V.transportChange γ).l * (a.v * D.E.basisMap v * a.l) * (V.transportChange γ.symm).l
  rw [D.E.basisMap_apply,D.moving.end_transport,hu,V.transportChange_symm,RationalChange.inv_l]
  change a.v * ((a.l * (V.transportChange γ).l * a.v) * D.E.basisMap v *
    (a.l * ((V.transportChange γ).v * a.v))) * a.l = _
  simp only [← mul_assoc,a.vl,one_mul]
  simp only [mul_assoc,a.vl,mul_one]

end
end ZilberPink.Coordinates.Variation
