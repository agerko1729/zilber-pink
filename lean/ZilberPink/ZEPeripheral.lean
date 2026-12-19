import ZilberPink.ZESections
import ZilberPink.ZECircle

/-!
# Lifting the peripheral circle

The label is realized by a positively oriented turn
around the puncture, with the initial lift taken in
the right sector.
-/

namespace ZilberPink.Energy.Hermitian

open Set EndAngle unitInterval

variable {F Ω : Type*} [TopologicalSpace Ω] {X : FlatCover F Ω} {p : ℂ} {r : ℝ} {U : Set ℂ}
    {D : EndSheets X p U} (h : D.Standard)

namespace EndSheets.Standard

include h

theorem upper_agree {z : ℂ} (hz : z ∈ piece U p (lobe 1)) : D.T.lift z = D.S.lift z := by
  have hu : D.v z = 0 := by rw [h.angle]; exact upper (by simpa [lobe] using hz.2)
  have he : z ∈ D.S.region ∩ D.T.region := by rw [h.right,h.left]; exact lobe_subset (.inl rfl) hz
  rcases D.overlap z he with he | he
  · exact he.2
  exact (zero_ne_one (hu.symm.trans he.1)).elim

theorem lower_transition {z : ℂ} (hz : z ∈ piece U p (lobe (-1))) :
    D.T.lift z = X.deck D.a (D.S.lift z) := by
  have hu : D.v z = 1 := by rw [h.angle]; exact lower (by simpa [lobe] using hz.2)
  have he : z ∈ D.S.region ∩ D.T.region := by rw [h.right,h.left]; exact lobe_subset (.inr rfl) hz
  rcases D.overlap z he with he | he
  · exact (one_ne_zero (hu.symm.trans he.1)).elim
  exact he.2

theorem peripheralAt (hr : 0 < r) (hm : ∀ t, around p r t ∈ U) :
    PeripheralLoopAt X p r (D.S.lift (around p r 0)) D.a := by
  let f := fun t : I => around p r t.val
  have hc : Continuous f := (continuous_around p r).comp continuous_subtype_val
  let T := D.T
  let S := D.S.shift D.a
  have hT : MapsTo f {t : I | t.val ≤ 1/2} T.region := by
    intro t ht
    rw [show T.region = _ from h.left]
    exact ⟨hm _,around_left p hr ⟨t.property.1,ht⟩⟩
  have hS : MapsTo f {t : I | 1/2 ≤ t.val} S.region := by
    intro t ht
    rw [show S.region = _ from h.right]
    exact ⟨hm _,around_right p hr ⟨ht,t.property.2⟩⟩
  let g := fun t : I => if t.val ≤ 1/2 then T.lift (f t) else S.lift (f t)
  have hg : Continuous g := by
    refine continuous_if_le continuous_subtype_val continuous_const
      (T.cont.comp hc.continuousOn hT) (S.cont.comp hc.continuousOn hS) ?_
    intro t ht
    change D.T.lift (around p r t.val) = X.deck D.a (D.S.lift (around p r t.val))
    rw [ht]
    exact h.lower_transition ⟨hm _,around_lower p hr⟩
  have h₀ : g 0 = D.S.lift (around p r 0) := by
    change (if (0 : ℝ) ≤ 1/2 then _ else _) = _
    rw [if_pos (by norm_num)]
    exact h.upper_agree ⟨hm _,around_upper p hr⟩
  have h₁ : g 1 = X.deck D.a (D.S.lift (around p r 0)) := by
    change (if (1 : ℝ) ≤ 1/2 then _ else _) = _
    rw [if_neg (by norm_num)]
    change X.deck D.a (D.S.lift (around p r 1)) = _
    rw [around_one]
  refine ⟨⟨⟨g,hg⟩,h₀,h₁⟩,fun t => ?_⟩
  change X.z (g t) = f t
  unfold g
  split_ifs with ht
  · exact T.proj _ (hT ht)
  exact S.proj _ (hS (le_of_not_ge ht))

theorem peripheral (hr : 0 < r) (hm : ∀ t, around p r t ∈ U) : PeripheralLoop X p r D.a :=
  ⟨_,h.peripheralAt hr hm⟩

end EndSheets.Standard
end ZilberPink.Energy.Hermitian
