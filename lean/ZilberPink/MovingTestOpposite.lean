import ZilberPink.MovingTestProjection

/-! # Dimensions of opposite Hodge steps -/

namespace ZilberPink.Coordinates.WeightEstimate

open Matrix Module SplitAnalytic

noncomputable section

variable {r : ℕ}

def bar (U : Submodule ℂ (Vec r)) : Submodule ℂ (Vec r) where
  carrier := {v | star v ∈ U}
  add_mem' := fun hu hv => by simpa only [Set.mem_setOf_eq,star_add] using U.add_mem hu hv
  zero_mem' := by simp
  smul_mem' := fun c _ hv => by simpa only [Set.mem_setOf_eq,star_smul] using U.smul_mem (star c) hv

theorem finrank_bar (U : Submodule ℂ (Vec r)) : finrank ℂ (bar U) = finrank ℂ U := by
  have h (W : Submodule ℂ (Vec r)) : finrank ℂ W ≤ finrank ℂ (bar W) := by
    let b := finBasis ℂ W
    let v := fun i => (⟨star (b i).val,by change star (star (b i).val) ∈ W;rw [star_star];exact (b i).property⟩ : bar W)
    have hi : LinearIndependent ℂ v := by
      apply Fintype.linearIndependent_iff.mpr
      intro c hc i
      have hh : ∑ j, star (c j) • b j = 0 := by
        apply Subtype.ext
        have he := congrArg (fun x : bar W => star x.val) hc
        simpa only [Submodule.coe_sum,Submodule.coe_smul,Submodule.coe_zero,star_sum,star_smul,star_zero,v,star_star] using he
      have he := Fintype.linearIndependent_iff.mp b.linearIndependent _ hh i
      simpa using congrArg star he
    simpa only [Fintype.card_fin] using hi.fintype_card_le_finrank
  refine le_antisymm ?_ (h U)
  have he : bar (bar U) = U := by ext x; change star (star x) ∈ U ↔ x ∈ U;rw [star_star]
  have hh := h (bar U)
  rwa [he] at hh

variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B L : Mat r}

theorem finrank_step_eq (a : Fin r → ℤ) (p : ℤ) (hd : L.det ≠ 0) (hb : B.det ≠ 0) :
    finrank ℂ (stepSpace a L p) = finrank ℂ (stepSpace a B p) := by
  have aux (A C : Mat r) (ha : A.det ≠ 0) (hc : C.det ≠ 0) :
      finrank ℂ (stepSpace a A p) ≤ finrank ℂ (stepSpace a C p) := by
    let R := (C * A⁻¹).mulVecLin
    have hi : Function.Injective R := by
      apply Function.LeftInverse.injective (g := (A * C⁻¹).mulVec)
      intro v
      change (A * C⁻¹).mulVec ((C * A⁻¹).mulVec v) = v
      rw [mulVec_mulVec,mul_assoc,← mul_assoc C⁻¹,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hc),
        one_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr ha),one_mulVec]
    have he := Filtered.map_add_kernel R (stepSpace a A p)
    rw [LinearMap.ker_eq_bot.mpr hi,inf_bot_eq,finrank_bot,add_zero] at he
    rw [← he]
    exact Submodule.finrank_mono (Submodule.map_le_iff_le_comap.mpr (fun _ hv => transport_step a A C ha hv))
  exact le_antisymm (aux _ _ hd hb) (aux _ _ hb hd)

theorem finrank_steps (hd : L.det ≠ 0) (h : Polarized w a Q B) (p : ℤ) :
    finrank ℂ (stepSpace a L p) + finrank ℂ (stepSpace a L (w+1-p)) = finrank ℂ (Vec r) := by
  rw [finrank_step_eq a p hd h.basis,finrank_step_eq a (w+1-p) hd h.basis]
  let U := stepSpace a B p
  let W := bar (stepSpace a B (w+1-p))
  have hi : U ⊓ W = ⊥ := by
    apply bot_unique
    rintro x ⟨hx,hy⟩
    have he := projector_kills a B h p (v := star x) hy
    rw [star_star,projector_fixes a B h.basis p hx] at he
    exact he
  have hs : U ⊔ W = ⊤ := by
    apply top_unique
    intro v _
    refine Submodule.mem_sup.mpr ⟨_,FixedPart.projection_mem a B p v,_,?_,FixedPart.projection_complement h p v⟩
    change star (star _) ∈ step a B (w+1-p)
    rw [star_star]
    exact FixedPart.projection_mem a B (w+1-p) (star v)
  have he := Submodule.finrank_sup_add_finrank_inf_eq U W
  rw [hi,hs,finrank_top,finrank_bot,add_zero] at he
  simpa only [U,W,finrank_bar] using he.symm

end
end ZilberPink.Coordinates.WeightEstimate
