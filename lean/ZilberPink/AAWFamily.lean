import ZilberPink.AAWParameter

/-!
# Projective coefficient parameters

Compactifying the parameter in its ambient projective space
preserves the original fibers of a closed family. The added
fibers are allowed to be arbitrary.
-/

namespace ZilberPink.Coordinates.ModelObj

open Set ProjectiveModel

variable (B : ModelObj) (hB : B.M.StableOverAlgebraics) {A : Set B.X}

include hB in
theorem exists_projective_coefficient_family (hA : IsClosed A) :
    ∃ (D : ModelObj) (R : D.ambient.X → Set B.X) (x : D.ambient.X),
      R x = A ∧ D.ambient.ClosedFamily B R ∧
      Chow.DefinedOverAlgebraics (D.ambient.M.segre B.M).chow {t | t.snd ∈ R t.fst} := by
  obtain ⟨D,F,x,hD,hx,hc,he⟩ := B.exists_coefficient_family hA
  let S := {t : D.M.Product B.M | t.snd ∈ F t.fst}
  let u : D.M.Product B.M → D.ambient.M.Product B.M := fun t => ⟨D.intoAmbient t.fst,t.snd⟩
  have hu : (D.M.segre B.M).SameCoordinates (D.ambient.M.segre B.M) u :=
    D.intoAmbient_coordinates.segre_right B.M
  let T := closure (u '' S)
  let R := fun y => {v | Product.mk y v ∈ T}
  have hR : {t : D.ambient.M.Product B.M | t.snd ∈ R t.fst} = T := rfl
  have hS : u ⁻¹' T = S := (hu.isEmbedding.isInducing.closure_eq_preimage_closure_image S).symm.trans hc.closure_eq
  have hf : R (D.intoAmbient x) = F x := by
    ext v
    exact Set.ext_iff.mp hS ⟨x,v⟩
  refine ⟨D,R,D.intoAmbient x,hf.trans hx,isClosed_closure,?_⟩
  rw [hR]
  have hP := D.M.stableOverAlgebraics_segre B.M hD hB
  have hQ := D.ambient.M.stableOverAlgebraics_segre B.M D.ambient_stable hB
  apply (hQ.definedOverAlgebraics_iff_invariant isClosed_closure).mpr
  intro σ
  have hh : hP.act σ '' S = S := by
    ext v
    obtain ⟨z,rfl⟩ := (hP.act σ).surjective v
    rw [(hP.act σ).injective.mem_set_image,D.M.act_segre B.M hD hB]
    change z.snd ∈ F z.fst ↔ hB.act σ z.snd ∈ F (hD.act σ z.fst)
    rw [← he hB,(hB.act σ).injective.mem_set_image]
  have hmap : hQ.act σ ∘ u = u ∘ hP.act σ := funext fun v => (hu.act_eq hP hQ σ v).symm
  rw [(hQ.act σ).image_closure,← image_comp,hmap,image_comp,hh]

variable {w : ℤ} (W : WeightedVariation B.M w)

include hB in
/-- One prescribed power per projective parameter suffices for
complex closed inputs in the original model. -/
theorem finiteOptima_of_projective_powers
    (h : ∀ (D : ModelObj) (R : D.ambient.X → Set B.X),
      Chow.DefinedOverAlgebraics (D.ambient.M.segre B.M).chow {t | t.snd ∈ R t.fst} →
      let i := (Order.height (whole D.ambient.X)).toNat + 1
      (optima (D.ambient.joint B W i).V.data.e (inside ((D.ambient.packed B).input R i))).Finite) :
    W.V.FiniteOptima := by
  intro A hA
  obtain ⟨D,R,x,hx,hc,hr⟩ := B.exists_projective_coefficient_family hB hA
  obtain ⟨_,hf⟩ := D.ambient.uniform_optima_of_power B R W hc (h D R hr)
  exact hx ▸ (hf x).1

end ZilberPink.Coordinates.ModelObj
