import ZilberPink.ACJBoxes

/-!
# The volume estimate for five signed boxes

The bound is uniform in both the moduli and the unread depths.
-/

namespace ZilberPink.DyadicOrbit.Readings

open Set
noncomputable section

variable {ι : Type} (M L : ι → ℕ)

variable [Fintype ι] [∀ i, NeZero (M i)]

theorem box_ncard (hl : ∀ i, L i ≤ M i) : (box M L).ncard = ∏ i, L i := by
  classical
  let e : (box M L) ≃ ((i : ι) → Fin (L i)) := {
    toFun := fun x i => ⟨(x.val i).val,x.property i⟩
    invFun := fun v => ⟨fun i => (v i).val,fun i => by
      change ((v i).val : ZMod (M i)).val < _
      rw [ZMod.val_natCast_of_lt ((v i).isLt.trans_le (hl i))]
      exact (v i).isLt⟩
    left_inv := fun x => Subtype.ext (funext fun i => ZMod.natCast_zmod_val (x.val i))
    right_inv := fun v => funext fun i => Fin.ext (ZMod.val_natCast_of_lt ((v i).isLt.trans_le (hl i))) }
  rw [← Nat.card_coe_set_eq,Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_pi]
  simp

theorem five_ncard (hl : ∀ i, L i ≤ M i) :
    (five (box M L)).ncard ≤ 5^Fintype.card ι * (box M L).ncard := by
  classical
  let f : ((i : ι) → Fin (5 * L i)) → Labels M :=
    fun v i => (v i).val - (L i : ZMod (M i)) - (L i : ZMod (M i))
  have hf : five (box M L) ⊆ f '' univ := by
    rintro _ ⟨a,ha,b,hb,c,hc,d,hd,e,he,rfl⟩
    let v (i : ι) := (a i).val + (L i - (b i).val) + (L i - (c i).val) + (d i).val + (e i).val
    have hv (i : ι) : v i < 5 * L i := by
      have h₁ := ha i
      have h₂ := hd i
      have h₃ := he i
      unfold v
      omega
    refine ⟨fun i => ⟨v i,hv i⟩,mem_univ _,funext fun i => ?_⟩
    change (v i : ZMod (M i)) - L i - L i = a i - b i - c i + d i + e i
    simp only [v,Nat.cast_add,Nat.cast_sub (hb i).le,Nat.cast_sub (hc i).le,ZMod.natCast_zmod_val]
    abel
  refine (ncard_le_ncard hf).trans ((ncard_image_le univ.toFinite).trans_eq ?_)
  rw [ncard_univ,Nat.card_eq_fintype_card,Fintype.card_pi,box_ncard _ _ hl]
  simp [Finset.prod_mul_distrib]

end

end ZilberPink.DyadicOrbit.Readings
