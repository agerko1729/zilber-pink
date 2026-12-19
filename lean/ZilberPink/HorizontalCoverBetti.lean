import ZilberPink.HorizontalCoverMap
import ZilberPink.HorizontalCoverInclusion

/-!
# An arithmetic target criterion for finite trace orbit

On a base admitting a faithful spread the linear extension
problem for a moving system can be tested with a regular
map to any stable model, without requiring an algebraic
family or a filtration on that target.
-/

namespace ZilberPink.Coordinates

open Set Function

variable {A : ModelObj} {z : A.X} {r : ℕ} (V : Variation A.M r)

def Variation.StableBetti (z : A.X) : Prop :=
  ∃ (B : ModelObj) (_ : B.M.StableOverAlgebraics) (f : A.X → B.X) (hf : A.M.RegularInCharts B.M f),
    BettiInclusion (hf.loops z) (V.piMatrices (A.M.point z))

theorem ModelObj.exists_betti_spread (A B : ModelObj) {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)
    (hb : B.M.StableOverAlgebraics) (z : A.X) (h : Nonempty (FaithfulSpread A z)) :
    ∃ D : FaithfulSpread A z, ∀ (r : ℕ) (V : Variation A.M r),
      BettiInclusion (hf.loops z) (V.piMatrices (A.M.point z)) → D.FiniteTraceOrbit V := by
  obtain ⟨D,g,hg,he⟩ := A.exists_faithful_spread_map B hf hb z h
  obtain ⟨k,hk⟩ := D.exists_loops_factor hf hg he
  refine ⟨D,fun _ V ⟨_,ρ,T,hi,ht⟩ => D.finite_of_total V (ρ.comp k) T hi fun a => ?_⟩
  have he : k (D.toPointedSpread.fiberLoops a) = hf.loops z a := DFunLike.congr_fun hk a
  rw [MonoidHom.comp_apply,he,ht]

theorem Variation.exists_finite_spread (h : Nonempty (FaithfulSpread A z)) (hv : V.StableBetti z) :
    ∃ D : FaithfulSpread A z, D.FiniteTraceOrbit V := by
  obtain ⟨B,hB,f,hf,ht⟩ := hv
  obtain ⟨D,hD⟩ := A.exists_betti_spread B hf hB z h
  exact ⟨D,hD _ V ht⟩

variable {V} (E : V.MonodromySplit A.smooth z)

theorem Variation.MonodromySplit.finite_spread_iff_stableBetti (h : Nonempty (FaithfulSpread A z)) :
    (∃ D : FaithfulSpread A z, D.FiniteTraceOrbit E.moving.variation) ↔ E.moving.variation.StableBetti z := by
  constructor
  · rintro ⟨D,hD⟩
    exact ⟨D.S,D.stableS,D.i,D.regular_i,(D.finite_iff_complex_inclusion E).mp hD⟩
  exact E.moving.variation.exists_finite_spread h

theorem ModelObj.exists_virtual_spread (A B : ModelObj) {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)
    (hb : B.M.StableOverAlgebraics) (z : A.X) {H : Subgroup (B.M.Loops (f z))}
    (hh : H.FiniteIndex) (hi : (hf.loops z).range ≤ H) (π : H →* A.M.Loops z)
    (he : ∀ a, π ⟨hf.loops z a,hi ⟨a,rfl⟩⟩ = a) :
    ∃ D : FaithfulSpread A z, ∀ (r : ℕ) (V : Variation A.M r), D.FiniteTraceOrbit V := by
  have hin : Injective (hf.loops z) := fun a b h =>
    (he a).symm.trans ((congrArg π (Subtype.ext h)).trans (he b))
  obtain ⟨D,g,hd,hg,hg'⟩ := A.exists_exact_spread_map B hf hb z
  obtain ⟨R,hR⟩ := A.exists_betti_spread B hf hb z ⟨⟨D,hd,D.faithful_of_map hf hin hg hg'⟩⟩
  exact ⟨R,fun r V => hR r V (BettiInclusion.of_virtual_retraction _ _ hh hi π he)⟩

end ZilberPink.Coordinates
