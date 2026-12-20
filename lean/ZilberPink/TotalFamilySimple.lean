import ZilberPink.TotalFamilyTest

/-! The fixed endomorphism criterion under irreducible complex
monodromy. -/

namespace ZilberPink.Fuchsian.TotalFamily

open Coordinates AffineLine EndHodge Matrix
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {V : Variation (model P) r} {x : Space P}

theorem noHighFixed_of_irreducible (hi : Scott.Irreducible (V.piMatrices ((model P).point x))) :
    NoHighFixed V.endomorphisms x := by
  intro u hu hs
  by_cases hr : r = 0
  · subst r
    exact funext fun i => Fin.elim0 i
  letI : NeZero r := ⟨hr⟩
  have he : ∀ g, unpack u * V.piMatrices ((model P).point x) g = V.piMatrices ((model P).point x) g * unpack u := by
    intro g
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    change FundamentalGroup.fromPath (.mk γ) = g at hγ
    subst g
    exact (((fixed_end_iff u).mp hu) _ ⟨γ,rfl⟩).symm.eq
  obtain ⟨c,hc⟩ := scalar_of_irreducible_commutant hi _ he
  have hd := (V.endomorphisms.polarized _ _ (V.covers x)).basis
  apply piece_high_zero hd _ hs
  apply (weightZero_piece_iff hd _ _).mpr
  intro t ht
  let B := torusOperator V.weight V.label (V.H x x) t
  have hd := (V.polarized x x (V.covers x)).basis
  have hB : B.det ≠ 0 := torus_invertible _ _ _ hd (torusOperator_mem _ _ _ hd ht)
  rw [zpow_zero,one_smul,←V.endomorphisms_weight,V.endomorphisms_torusOperator (V.covers x) ht]
  apply (unpackEquiv r).injective
  change unpack ((action B).mulVec u) = unpack u
  rw [action,unpack_mulVec,hc,mul_smul_comm,mul_one,smul_mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB)]

end
end ZilberPink.Fuchsian.TotalFamily
