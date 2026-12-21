import ZilberPink.BKUCrossRetained

/-!
# Descent with dominant projections to two factors

No simplicity or orbit-dimension hypothesis is needed
on the two variations. The factors can have arbitrary
dimension and the subvariety can have singularities.
-/

namespace ZilberPink.Coordinates

open Set
noncomputable section

namespace Variation

variable {A B : ModelObj} {r s : ℕ} (V : Variation A.M r) (W : Variation B.M s)
    (hw : W.weight = V.weight) (hb : (A.product B).M.StableOverAlgebraics)
    {Y : Subvariety (A.product B).X}
    (h₁ : (A.M.regular_fst B.M).imageClosure Y = whole A.X)
    (h₂ : (A.M.regular_snd B.M).imageClosure Y = whole B.X)
    (hr : (V.productSum W hw).data.a Y < (V.productSum W hw).data.a (whole (A.product B).X))

include h₁ h₂ in
theorem product_envelope_eq :
    (V.productSum W hw).data.a (hb.envelope Y) = (V.productSum W hw).data.a Y := by
  have he (C : ModelObj) (f : (A.product B).X → C.X) (hf : (A.product B).M.RegularInCharts C.M f)
      (h : hf.imageClosure Y = whole C.X) : hf.imageClosure Y = hf.imageClosure (hb.envelope Y) :=
    le_antisymm (closure_mono (image_mono (hb.le_envelope Y))) (h.symm ▸ le_whole _)
  exact V.domain_envelope_of_product_images W hw (A.M.regular_fst B.M) (A.M.regular_snd B.M) hb
    (he A _ _ h₁) (he B _ _ h₂)

include hb h₁ h₂ in
theorem product_special_defined (hY : Y ∈ (V.productSum W hw).pathSpecial) :
    Chow.DefinedOverAlgebraics (A.product B).M.chow (Y : Set (A.product B).X) :=
  ((V.productSum W hw).pathSpecial_defined_iff_envelope (B := A.product B) hb hY).mpr
    (V.product_envelope_eq W hw hb h₁ h₂)

include hb h₁ h₂ hr in
theorem product_divisor_defined (hd : sdim (whole (A.product B).X) ≤ sdim Y + 1) :
    Chow.DefinedOverAlgebraics (A.product B).M.chow (Y : Set (A.product B).X) := by
  have ht := (V.product_envelope_eq W hw hb h₁ h₂).trans_lt hr
  apply (hb.envelope_eq_iff Y).mp
  by_contra hn
  have hm := sdim_strictMono (A.product B).smooth.1
  have hu := hm (lt_of_le_of_ne (hb.le_envelope Y) (Ne.symm hn))
  have hv := hm (lt_of_le_of_ne (le_whole (hb.envelope Y)) (fun he => ht.ne (congrArg _ he)))
  omega

end Variation
end
end ZilberPink.Coordinates
