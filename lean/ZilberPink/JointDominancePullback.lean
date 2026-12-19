import ZilberPink.MultisectionMarking

/-!
# Comparing moving loop representations under pullback

An equality on monodromy spaces at the chosen point
identifies the loop representations of the two moving
adjoints there.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit

open Set Function EndHodge
noncomputable section

variable {A C : ModelObj} {f : C.X → A.X} {hf : C.M.RegularInCharts A.M f}
    {r : ℕ} {V : Variation A.M r} {z : C.X} (D : V.MonodromySplit A.smooth (f z))
    (E : (V.pullback hf).MonodromySplit C.smooth z)

theorem exists_pullback_loop_isomorphism (h : (V.pullback hf).monodromySpace z = V.monodromySpace (f z)) :
    ∃ X : Matrix (Fin E.s) (Fin D.s) ℂ, Bijective X.mulVec ∧
      ∀ g, E.moving.variation.piMatrices (C.M.point z) g * X = X * (D.moving.variation.pullback hf).piMatrices (C.M.point z) g := by
  let X := E.E.L * D.E.A
  have hm : E.E.space = D.E.space := E.monodromy.trans (h.trans D.monodromy.symm)
  have he (v : Vec D.s) : E.E.A.mulVec (X.mulVec v) = D.E.A.mulVec v := by
    rw [show X = E.E.L * D.E.A from rfl,← Matrix.mulVec_mulVec]
    apply E.E.project
    rw [hm]
    exact D.E.mem_space v
  refine ⟨X,⟨fun u v hh => D.E.injective ((he u).symm.trans ((congrArg E.E.A.mulVec hh).trans (he v))),?_⟩,
    fun g => Matrix.ext_iff_mulVec.mpr fun v => E.E.basisMap_injective ?_⟩
  · intro w
    have hw : E.E.A.mulVec w ∈ D.E.space := hm.le (E.E.mem_space w)
    obtain ⟨v,hv⟩ := hw
    exact ⟨v,E.E.injective ((he v).trans hv)⟩
  have hb (u : Vec D.s) : E.E.basisMap (X.mulVec u) = D.E.basisMap u := congrArg unpack (he u)
  rw [← Matrix.mulVec_mulVec,E.moving.basis_pi,hb,← Matrix.mulVec_mulVec,hb,
    D.moving.variation.piMatrices_pullback,V.piMatrices_pullback]
  change V.piMatrices (A.M.point (f z)) (hf.loops z g) * D.E.basisMap v * V.piMatrices (A.M.point (f z)) (hf.loops z g⁻¹) =
    D.E.basisMap ((D.moving.variation.piMatrices (A.M.point (f z)) (hf.loops z g)).mulVec v)
  rw [D.moving.basis_pi,_root_.map_inv]

theorem loopInclusion_pullback (h : (V.pullback hf).monodromySpace z = V.monodromySpace (f z)) :
    E.moving.variation.LoopInclusion (D.moving.variation.pullback hf) z := by
  obtain ⟨X,hi,he⟩ := D.exists_pullback_loop_isomorphism E h
  exact ⟨X,hi.1,he⟩

end
end ZilberPink.Coordinates.Variation.MonodromySplit
