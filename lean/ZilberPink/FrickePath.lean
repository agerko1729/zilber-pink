import ZilberPink.FrickeQuarter

/-!
# The label of a circle from the two overlap strips
-/

namespace ZilberPink.Fricke

open Set PathCover Energy.Hermitian Energy.Cut
noncomputable section

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {X : FlatCover F Ω}
    {S T : Sheet X} {l u : F} {p r : ℝ}

theorem circle_label (hd : RightDeck X)
    (hs : S.region = axis.safe points 1) (ht : T.region = axis.safe points (-1))
    (hr : 0 < r) (hm : ∀ t : ℝ, around p r t ∈ (points : Set ℂ)ᶜ)
    (hl : ∀ z : ℂ, z.re = p-r → X.deck l (S.lift z) = T.lift z)
    (hu : ∀ z : ℂ, z.re = p+r → X.deck u (S.lift z) = T.lift z) :
    PeripheralLoop X p r (u*l⁻¹) := by
  let f := fun t : unitInterval => around p r t.val
  have hc : Continuous f := (EndAngle.continuous_around _ _).comp continuous_subtype_val
  let L : Set unitInterval := {t | t.val ≤ 1/4}
  let M : Set unitInterval := {t | t.val ∈ Icc (1/4) (3/4)}
  let R : Set unitInterval := {t | 3/4 ≤ t.val}
  have hL : IsClosed L := isClosed_le continuous_subtype_val continuous_const
  have hM : IsClosed M := isClosed_Icc.preimage continuous_subtype_val
  have hR : IsClosed R := isClosed_le continuous_const continuous_subtype_val
  have h₁ : MapsTo f (L ∪ R) S.region := by
    intro t h
    rw [hs]
    exact safe (hm _) 1 one_ne_zero (by simpa using circle_upper p hr t.2 h)
  have h₂ : MapsTo f M T.region := by
    intro t h
    rw [ht]
    exact safe (hm _) (-1) (by norm_num) (by simpa using circle_lower p hr h)
  let U := T.shift l⁻¹
  let V := S.shift (u*l⁻¹)
  let g := fun t : unitInterval => if t.val ≤ 1/4 then S.lift (f t)
    else if 3/4 ≤ t.val then V.lift (f t) else U.lift (f t)
  have el : EqOn g (S.lift ∘ f) L := fun _ h => if_pos h
  have er : EqOn g (V.lift ∘ f) R := by
    intro t h
    change 3/4 ≤ t.val at h
    simp only [g,if_neg (show ¬ t.val ≤ 1/4 by linarith),if_pos h,Function.comp_apply]
  have em : EqOn g (U.lift ∘ f) M := by
    intro t h
    by_cases hlt : t.val ≤ 1/4
    · rw [el hlt]
      change S.lift (f t) = X.deck l⁻¹ (T.lift (f t))
      have he : (f t).re = p-r := by unfold f; rw [le_antisymm hlt h.1,circle_left]
      rw [← hl _ he,← hd.mul,mul_inv_cancel,hd.one]
    by_cases hrt : 3/4 ≤ t.val
    · rw [er hrt]
      change X.deck (u*l⁻¹) (S.lift (f t)) = X.deck l⁻¹ (T.lift (f t))
      have he : (f t).re = p+r := by unfold f; rw [le_antisymm h.2 hrt,circle_right]
      rw [hd.mul,hu _ he]
    simp only [g,if_neg hlt,if_neg hrt,Function.comp_apply]
  have cl : ContinuousOn g L := (S.cont.comp hc.continuousOn (fun t h => h₁ (.inl h))).congr el
  have cr : ContinuousOn g R := (V.cont.comp hc.continuousOn (fun t h => h₁ (.inr h))).congr er
  have cm : ContinuousOn g M := (U.cont.comp hc.continuousOn h₂).congr em
  have ht' (t : unitInterval) : t ∈ (L ∪ R) ∪ M := by
    rcases le_total t.val (1/4) with h | h
    · exact .inl (.inl h)
    rcases le_total (3/4) t.val with k | k
    · exact .inl (.inr k)
    exact .inr ⟨h,k⟩
  have cg : Continuous g := continuousOn_univ.mp
    (((cl.union_of_isClosed cr hL hR).union_of_isClosed cm (hL.union hR) hM).mono (fun t _ => ht' t))
  have e₀ : g 0 = S.lift (f 0) := el (by norm_num [L])
  have e₁ : g 1 = X.deck (u*l⁻¹) (S.lift (f 0)) := by
    rw [er (show 1 ∈ R by norm_num [R])]
    change X.deck _ (S.lift (around p r 1)) = _
    rw [EndAngle.around_one]
    rfl
  refine ⟨_,⟨⟨g,cg⟩,e₀,e₁⟩,fun t => ?_⟩
  change X.z (g t) = f t
  rcases ht' t with (h | h) | h
  · rw [el h]; exact S.proj _ (h₁ (.inl h))
  · rw [er h]; exact V.proj _ (h₁ (.inr h))
  rw [em h]; exact U.proj _ (h₂ h)

end
end ZilberPink.Fricke
