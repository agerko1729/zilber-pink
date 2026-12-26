import ZilberPink.Spectrum.Presentations.Bounded

/-!
# Comparing truncations before assuming a finite real volume

The shifted gains still take values in the ordered group. Clipping
between two shifts of an anchor gives a bounded lattice point.
The error of clipping at radius r is controlled by the two gains
against the anchor at threshold r. For two clips at r ≤ s we
obtain a tail bound with threshold r+t for every t ≥ 0.

This gives a route to the unbounded part of §B3 of OpenAI,
*Adelic comparison for tensors and Hodge filtrations*, without
assuming a probability law on the unbounded part in advance.
-/

namespace ZilberPink.Spectrum.Presentation.Shifted
noncomputable section
variable {α : Type*} {L : Ultrafilter α} {X : Type*} [Lattice X] (T : Shifted L X)

def gain (x y : X) := T.v (x ⊔ y) - T.v x

def call (x y : X) (t : ℝ) := T.gain (T.sh t x) y

theorem gain_shift (x y : X) (a : ℝ) : T.gain (T.sh a x) (T.sh a y) = T.gain x y := by
  simp only [gain,← (T.sh a).map_sup,T.unit,add_sub_add_right_eq_sub]

theorem call_neg (x y : X) (t : ℝ) : T.call x y t = T.gain x (T.sh (-t) y) := by
  rw [call,← T.gain_shift _ _ (-t),T.add,neg_add_cancel,T.zero]

theorem call_zero (x y : X) : T.call x y 0 = T.gain x y := by rw [call,T.zero]

theorem gain_nonneg (x y : X) : 0 ≤ T.gain x y := sub_nonneg.mpr (T.mono le_sup_left)

theorem gain_meet (x y : X) : T.gain x y = T.v y - T.v (x ⊓ y) := by
  unfold gain
  rw [sub_eq_sub_iff_add_eq_add,add_comm (T.v y)]
  exact T.val x y

theorem gain_left {x y : X} (h : x ≤ y) (z : X) : T.gain y z ≤ T.gain x z := by
  rw [gain_meet,gain_meet]
  exact sub_le_sub_left (T.mono (inf_le_inf_right z h)) _

theorem gain_right (x : X) {y z : X} (h : y ≤ x ⊔ z) : T.gain x y ≤ T.gain x z :=
  sub_le_sub_right (T.mono (sup_le le_sup_left h)) _

theorem gain_triangle (x y z : X) : T.gain x z ≤ T.gain x y + T.gain y z := calc
  _ ≤ T.gain x (y ⊔ z) := T.gain_right x (le_sup_right.trans le_sup_right)
  _ = T.gain x y + T.gain (x ⊔ y) z := by unfold gain; rw [sup_assoc]; abel
  _ ≤ _ := add_le_add_right (T.gain_left le_sup_right z) _

theorem call_compare (x y u v : X) (t : ℝ) :
    T.call x y t ≤ T.call u v t + T.gain x u + T.gain v y := by
  unfold call
  calc
    _ ≤ T.gain (T.sh t x) (T.sh t u) + T.gain (T.sh t u) y := T.gain_triangle _ _ _
    _ ≤ T.gain x u + (T.gain (T.sh t u) v + T.gain v y) := by
      rw [T.gain_shift]
      exact add_le_add_right (T.gain_triangle _ _ _) _
    _ = _ := by abel

variable (O x : X)

def clip (r : ℝ) : T.Bounded O :=
  ⟨(x ⊓ T.sh r O) ⊔ T.sh (-r) O, -r, max r (-r), le_sup_right,
    sup_le (inf_le_right.trans (T.order O (le_max_left _ _))) (T.order O (le_max_right _ _))⟩

theorem gain_clip (r : ℝ) : T.gain x (T.clip O x r).val ≤ T.call x O r := by
  rw [call_neg]
  exact T.gain_right x (sup_le_sup_right inf_le_left _)

theorem clip_gain (r : ℝ) : T.gain (T.clip O x r).val x ≤ T.call O x r := by
  rw [call,gain_meet,gain_meet,inf_comm (T.sh r O)]
  exact sub_le_sub_left (T.mono (le_inf le_sup_left inf_le_left)) _

private theorem move_up (x : X) {t : ℝ} (ht : 0 ≤ t) : x ≤ T.sh t x :=
  (T.zero x).ge.trans (T.order x ht)

theorem clip_forward {r s t : ℝ} (hrs : r ≤ s) (ht : 0 ≤ t) :
    T.call (T.clip O x r).val (T.clip O x s).val t ≤ T.call O x (r+t) := by
  let y := T.sh t (T.clip O x r).val
  have ha : T.sh (-s) O ≤ y :=
    ((T.order O (neg_le_neg hrs)).trans le_sup_right).trans (T.move_up _ ht)
  have hb : T.sh (r+t) O ⊓ x ≤ y := by
    have e := (T.sh t).monotone (show x ⊓ T.sh r O ≤ (T.clip O x r).val from le_sup_left)
    rw [(T.sh t).map_inf,T.add,add_comm t r] at e
    exact (le_inf (inf_le_right.trans (T.move_up x ht)) inf_le_left).trans e
  calc
    _ ≤ T.gain y x := T.gain_right y (sup_le (inf_le_left.trans le_sup_right) (ha.trans le_sup_left))
    _ ≤ _ := by
      rw [call,gain_meet,gain_meet]
      exact sub_le_sub_left (T.mono (le_inf hb inf_le_right)) _

theorem clip_reverse {r s t : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (ht : 0 ≤ t) :
    T.call (T.clip O x s).val (T.clip O x r).val t ≤ T.call x O (r+t) := by
  let y := T.sh t (T.clip O x s).val
  have ha : x ⊓ T.sh r O ≤ y :=
    ((inf_le_inf_left x (T.order O hrs)).trans le_sup_left).trans (T.move_up _ ht)
  have hb : T.sh t x ⊓ T.sh (-r) O ≤ y := by
    have e := (T.sh t).monotone (show x ⊓ T.sh s O ≤ (T.clip O x s).val from le_sup_left)
    rw [(T.sh t).map_inf,T.add] at e
    exact (inf_le_inf_left _ (T.order O (by linarith))).trans e
  calc
    _ ≤ T.gain y (T.sh (-r) O) := T.gain_right y (sup_le (ha.trans le_sup_left) le_sup_right)
    _ ≤ T.gain (T.sh t x) (T.sh (-r) O) := by
      rw [gain_meet,gain_meet]
      exact sub_le_sub_left (T.mono (le_inf hb inf_le_right)) _
    _ = _ := by rw [← T.gain_shift _ _ r,T.add,T.add,add_neg_cancel,T.zero,call]

end
end ZilberPink.Spectrum.Presentation.Shifted
