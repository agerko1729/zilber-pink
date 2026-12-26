import ZilberPink.Spectrum.Presentations.Component

/-!
# Stability of the integrable component

The sum of the two gains for joins and meets contracts
already in the ordered group. Changing the anchor splits
the threshold in half and adds the two rescaled envelopes.
See §B3 of OpenAI, *Adelic comparison for tensors and
Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation.Shifted
open Filter Set MeasureTheory
open scoped Topology
noncomputable section
variable {α : Type*} {L : Ultrafilter α} {X : Type*} [Lattice X] (T : Shifted L X)

theorem call_triangle (x y z : X) (s t : ℝ) :
    T.call x z (s+t) ≤ T.call x y s + T.call y z t := by
  unfold call
  rw [add_comm s t, ← T.add, ← T.gain_shift (T.sh s x) y t]
  exact T.gain_triangle _ _ _

theorem call_lattice (x y u v : X) (t : ℝ) :
    T.call (x ⊔ u) (y ⊔ v) t + T.call (x ⊓ u) (y ⊓ v) t ≤ T.call x y t + T.call u v t := by
  unfold call gain
  rw [(T.sh t).map_sup, (T.sh t).map_inf, sub_add_sub_comm, sub_add_sub_comm, T.val]
  apply sub_le_sub_right
  rw [← T.val (T.sh t x ⊔ y) (T.sh t u ⊔ v), sup_sup_sup_comm]
  apply add_le_add_right
  exact T.mono (le_inf (sup_le_sup inf_le_left inf_le_left) (sup_le_sup inf_le_right inf_le_right))

/-! ## Bounded points -/

private theorem bounded_test {Y : Type*} [Lattice Y] (V : Transport.Volume Y) (x y : Y) :
    IntegrableOn (V.F x y) (Ioi 0) ∧ Tendsto (V.F x y) atTop (𝓝 0) := by
  obtain ⟨b,hb⟩ := V.cover y x
  have he {t} (h : b ≤ t) : V.F x y t = 0 := V.F_zero (hb.trans (V.order x h))
  have hi : IntegrableOn (V.F x y) (Ioc 0 b) := (V.F_continuous x y).integrableOn_Ioc
  refine ⟨hi.of_forall_diff_eq_zero measurableSet_Ioi ?_, tendsto_const_nhds.congr' ?_⟩
  · exact fun t ht => he (le_of_not_ge fun h => ht.2 ⟨ht.1,h⟩)
  exact (eventually_ge_atTop b).mono fun _ h => (he h).symm

def tails_bounded (O : X) (x : T.Bounded O) : T.Tails O x.val := by
  let V := T.volume O
  let o := T.anchor O
  have h := bounded_test V o x
  have k := bounded_test V x o
  refine ⟨fun t => V.F o x t + V.F x o t, h.1.add k.1, by simpa using h.2.add k.2, ?_, ?_⟩
  · intro t _
    rw [map_add, T.const_test, T.const_test]
    exact le_add_of_nonneg_right (T.gain_nonneg _ _)
  intro t _
  rw [map_add, T.const_test, T.const_test]
  exact le_add_of_nonneg_left (T.gain_nonneg _ _)

/-! ## Changes of anchor and lattice operations -/

namespace Tails
variable {T} {O x y : X} (H : T.Tails O x)

def symm : T.Tails x O := ⟨H.f,H.integrable,H.vanishes,H.reverse,H.forward⟩

def trans (K : T.Tails x y) : T.Tails O y where
  f t := H.f (t/2) + K.f (t/2)
  integrable := by
    have hi := integrableOn_Ioi_comp_mul_right_iff (H.f + K.f) 0 (by norm_num : (0:ℝ)<2⁻¹)
    rw [zero_mul] at hi
    simpa only [Pi.add_apply, div_eq_mul_inv] using hi.mpr (H.integrable.add K.integrable)
  vanishes := by
    have ht : Tendsto (fun t : ℝ => t/2) atTop atTop := tendsto_id.atTop_div_const zero_lt_two
    simpa only [Function.comp_def, add_zero] using (H.vanishes.add K.vanishes).comp ht
  forward t ht := by
    have h₂ : 0 ≤ t/2 := by positivity
    have h := T.call_triangle O x y (t/2) (t/2)
    rw [add_halves] at h
    rw [map_add]
    exact h.trans (add_le_add (H.forward _ h₂) (K.forward _ h₂))
  reverse t ht := by
    have h₂ : 0 ≤ t/2 := by positivity
    have h := T.call_triangle y x O (t/2) (t/2)
    rw [add_halves] at h
    rw [map_add, add_comm]
    exact h.trans (add_le_add (K.reverse _ h₂) (H.reverse _ h₂))

def shift (a : ℝ) : T.Tails O (T.sh a x) :=
  H.trans (T.tails_bounded x ⟨T.sh a x,a,a,le_rfl,le_rfl⟩)

variable (K : T.Tails O y)
local notation "c" => Asymptotic.const (L : Filter α)

private theorem forward_sum (t : ℝ) (ht : 0 ≤ t) :
    T.call O (x ⊔ y) t + T.call O (x ⊓ y) t ≤ c (H.f t + K.f t) := by
  have h := T.call_lattice O x O y t
  rw [sup_idem, inf_idem] at h
  rw [map_add]
  exact h.trans (add_le_add (H.forward t ht) (K.forward t ht))

private theorem reverse_sum (t : ℝ) (ht : 0 ≤ t) :
    T.call (x ⊔ y) O t + T.call (x ⊓ y) O t ≤ c (H.f t + K.f t) := by
  have h := T.call_lattice x O y O t
  rw [sup_idem, inf_idem] at h
  rw [map_add]
  exact h.trans (add_le_add (H.reverse t ht) (K.reverse t ht))

def sup : T.Tails O (x ⊔ y) where
  f t := H.f t + K.f t
  integrable := H.integrable.add K.integrable
  vanishes := by simpa using H.vanishes.add K.vanishes
  forward t ht := (le_add_of_nonneg_right (T.gain_nonneg _ _)).trans (H.forward_sum K t ht)
  reverse t ht := (le_add_of_nonneg_right (T.gain_nonneg _ _)).trans (H.reverse_sum K t ht)

def inf : T.Tails O (x ⊓ y) where
  f t := H.f t + K.f t
  integrable := H.integrable.add K.integrable
  vanishes := by simpa using H.vanishes.add K.vanishes
  forward t ht := (le_add_of_nonneg_left (T.gain_nonneg _ _)).trans (H.forward_sum K t ht)
  reverse t ht := (le_add_of_nonneg_left (T.gain_nonneg _ _)).trans (H.reverse_sum K t ht)

end Tails
end
end ZilberPink.Spectrum.Presentation.Shifted
