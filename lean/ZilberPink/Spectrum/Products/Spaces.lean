import ZilberPink.Spectrum.Products.Compose
import ZilberPink.Spectrum.Products.Distribution

/-!
# Products at a common signal scale

Each factor has its own catalogue of wire generators and output
register. Volumes are divided by the signal times the output
dimension. In these units they add on tensor products.
-/

namespace ZilberPink.Spectrum.Presentation
open Filter
open scoped Topology
noncomputable section
variable {α : Type*} {l : Filter α} {M : Scales l}

/-- Wire generators and a nonempty output register at every index. -/
structure Small (M : Scales l) where
  catalogue : ∀ a, WireCatalogue (M.P a).κ
  V : α → Type
  [finite : ∀ a, Fintype (V a)]
  [inh : ∀ a, Nonempty (V a)]

attribute [instance] Small.finite Small.inh

namespace Small
variable (T S : Small M) {R : ℝ} (hr : 0 < R)

abbrev mul : Small M where
  catalogue a := (T.catalogue a).mul (S.catalogue a)
  V a := T.V a × S.V a

abbrev scale : Scales l :=
  { M with
    P := fun a => (T.catalogue a).data (M.P a)
    s := fun a => Fintype.card (T.V a) * R
    pos := fun _ => by positivity }

abbrev families := Family (T.scale hr) T.V
abbrev calculus := (T.scale hr).calculus T.V

variable {T S hr} (A : T.families hr) (B : S.families hr) (k : Complement.Order)

private theorem bounds :
    ∃ (C : ℝ) (d : ℕ), ∀ᶠ a in l,
      ((((T.mul S).scale hr).P a).count ((A.sys a).multiple (B.sys a) k):ℝ) ≤ (M.B a+1)^d ∧
      ((((T.mul S).scale hr).P a).dimension ((A.sys a).multiple (B.sys a) k):ℝ) ≤
        C*((T.mul S).scale hr).s a := by
  obtain ⟨c,d,hc⟩ := A.size
  obtain ⟨c',d',hc'⟩ := B.size
  refine ⟨c*c'*R,d+d',?_⟩
  filter_upwards [hc,hc'] with a ha hb
  have h₁ := mul_le_mul ha.1 hb.1 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans ha.1)
  have h₂ := mul_le_mul ha.2 hb.2 (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans ha.2)
  constructor
  · erw [WireCatalogue.count_multiple,Nat.cast_mul,pow_add]
    exact h₁
  erw [WireCatalogue.dimension_multiple,Nat.cast_mul]
  refine h₂.trans_eq ?_
  change c*(Fintype.card (T.V a)*R) * (c'*(Fintype.card (S.V a)*R)) =
    c*c'*R*(Fintype.card (T.V a × S.V a)*R)
  rw [Fintype.card_prod,Nat.cast_mul]
  ring

def combine : (T.mul S).families hr :=
  ⟨fun a => (A.sys a).multiple (B.sys a) k,bounds A B k⟩

private theorem error_zero :
    Tendsto (fun a => (M.P a).allowance (((T.scale hr).P a).count (A.sys a))) l (𝓝 0) := by
  obtain ⟨_,d,h⟩ := A.size
  exact M.allowance_zero _ (M.height_log _ d (h.mono fun _ ha => ha.1))

theorem value_combine : (combine A B k).value = A.value + B.value := by
  unfold Family.value
  rw [← map_add]
  apply (Asymptotic.mk_eq _ _ _).mpr
  obtain ⟨C,_,hc⟩ := (combine A B k).size
  have hz := ((error_zero A).add (error_zero B)).const_mul (24*C)
  rw [add_zero,mul_zero] at hz
  refine squeeze_zero_norm' ?_ hz
  filter_upwards [hc] with a ha
  let s := ((T.mul S).scale hr).s a
  have hs : 0 < s := ((T.mul S).scale hr).pos a
  let X := ((T.scale hr).P a).original (A.sys a)
  let Y := ((S.scale hr).P a).original (B.sys a)
  let Z := (((T.mul S).scale hr).P a).original ((A.sys a).multiple (B.sys a) k)
  let m : ℝ := Fintype.card (T.V a)
  let n : ℝ := Fintype.card (S.V a)
  have hm : 0 < m := by unfold m; positivity
  have hn : 0 < n := by unfold n; positivity
  have he : X/(m*R)+Y/(n*R) = (n*X+m*Y)/s := by
    change _ = (n*X+m*Y)/(Fintype.card (T.V a × S.V a)*R)
    rw [Fintype.card_prod,Nat.cast_mul]
    change _ = (n*X+m*Y)/(m*n*R)
    field_simp
  change ‖Z/s - (X/(m*R)+Y/(n*R))‖ ≤ _
  rw [he,← sub_div,Real.norm_eq_abs,abs_div,abs_of_pos hs,div_le_iff₀ hs]
  have hb := (T.catalogue a).original_multiple (M.P a) (S.catalogue a) (A.sys a) (B.sys a) k
  have hd := ha.2
  change ((((T.catalogue a).mul (S.catalogue a)).data (M.P a)).dimension
    ((A.sys a).multiple (B.sys a) k):ℝ) ≤ C*s at hd
  rw [WireCatalogue.dimension_multiple,Nat.cast_mul] at hd
  refine hb.trans ?_
  rw [mul_assoc (24:ℝ) _ (_:ℝ),mul_right_comm (24*C)]
  refine mul_le_mul_of_nonneg_right ?_
    (add_nonneg ((M.P a).allowance_nonneg _) ((M.P a).allowance_nonneg _))
  exact (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 24)).trans_eq (mul_assoc _ _ _).symm

end Small
end
end ZilberPink.Spectrum.Presentation

/-!
## The class of a product of two families

Order independence and volume additivity turn the two
literal distributivity rules into equality of relative gains.
-/

namespace ZilberPink.Spectrum.Presentation.Small
open Filter
noncomputable section
variable {α : Type*} {l : Filter α} {M : Scales l} {T S : Small M} {R : ℝ} {hr : 0 < R}
    (A A' : T.families hr) (B B' : S.families hr)
local notation "D" => calculus (mul T S) hr
local notation "E" => calculus T hr
local notation "F" => calculus S hr

theorem same_order (k : Complement.Order) :
    (D).point (combine A B k) = (D).point (combine A B .minimal) := by
  apply (D).eq_of_value_eq
  · exact (D).le_of_inc (Eventually.of_forall fun a => (A.sys a).multiple_minimal (B.sys a) k)
  exact (value_combine A B k).trans (value_combine A B .minimal).symm

private theorem literal_eq (h : ∀ a, (A.sys a).Literal (A'.sys a) 1 ∧ (A'.sys a).Literal (A.sys a) 1) :
    (E).point A = (E).point A' :=
  le_antisymm ((E).le_of_inc (Eventually.of_forall fun a => (h a).1))
    ((E).le_of_inc (Eventually.of_forall fun a => (h a).2))

private theorem join_point (X Y : T.families hr) :
    (E).point (X.join Y) = (E).point X ⊔ (E).point Y := rfl

theorem join_left :
    (D).point (combine (A.join A') B .second) =
      (D).point (combine A B .second) ⊔ (D).point (combine A' B .second) := by
  rw [←join_point]
  exact literal_eq _ _ fun t => (A.sys t).join_multiple (A'.sys t) (B.sys t)

theorem shift_left (r : ℝ) :
    (D).point (combine (A.shift r) B .second) = (D).point ((combine A B .second).shift r) :=
  literal_eq _ _ fun t => (A.sys t).scale_multiple (B.sys t) (r/(M.P t).τ)

theorem gap_left :
    (D).gap (combine A B .second) (combine A' B .second) = (E).gap A A' := by
  change (D).value ((D).point (combine A B .second) ⊔ (D).point (combine A' B .second)) -
    (combine A' B .second).value = (A.join A').value - A'.value
  rw [←join_left]
  change (combine (A.join A') B .second).value - _ = _
  rw [value_combine,value_combine]
  abel

theorem join_right :
    (D).point (combine A (B.join B') .first) =
      (D).point (combine A B .first) ⊔ (D).point (combine A B' .first) := by
  rw [←join_point]
  exact literal_eq _ _ fun t => (A.sys t).multiple_join (B.sys t) (B'.sys t)

theorem shift_right (r : ℝ) :
    (D).point (combine A (B.shift r) .first) = (D).point ((combine A B .first).shift r) :=
  literal_eq _ _ fun t => (A.sys t).multiple_scale (B.sys t) (r/(M.P t).τ)

theorem gap_right :
    (D).gap (combine A B .first) (combine A B' .first) = (F).gap B B' := by
  change (D).value ((D).point (combine A B .first) ⊔ (D).point (combine A B' .first)) -
    (combine A B' .first).value = (B.join B').value - B'.value
  rw [←join_right]
  change (combine A (B.join B') .first).value - _ = _
  rw [value_combine,value_combine]
  abel

end
end ZilberPink.Spectrum.Presentation.Small

/-!
## Tensor products on the small presentation quotient

A fixed operand preserves directed gaps and shifts. This
makes the class of the minimal presentation independent of
both representatives. See §B5 of OpenAI, *Adelic comparison
for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation.Small
open Filter
noncomputable section
variable {α : Type*} {l : Filter α} {M : Scales l} {T S : Small M} {R : ℝ} {hr : 0 < R}
    (A A' : T.families hr) (B B' : S.families hr)
local notation "D" => calculus (mul T S) hr
local notation "E" => calculus T hr
local notation "F" => calculus S hr

private def rightFixed : (E).Space →o (D).Space := (E).lift (D) (fun A => combine A B .second)
  (fun {a b} h => ((D).le_iff_gap _ _).mpr ((gap_left a b B).trans (((E).le_iff_gap _ _).mp h)))

private def leftFixed : (F).Space →o (D).Space := (F).lift (D) (fun B => combine A B .first)
  (fun {a b} h => ((D).le_iff_gap _ _).mpr ((gap_right A a b).trans (((F).le_iff_gap _ _).mp h)))

def product (x : (E).Space) (y : (F).Space) : (D).Space :=
  rightFixed (T:=T) ((F).point_surjective y).choose x

theorem product_point (k : Complement.Order) :
    product ((E).point A) ((F).point B) = (D).point (combine A B k) := by
  let C := ((F).point_surjective ((F).point B)).choose
  have h : (F).point C = (F).point B := ((F).point_surjective ((F).point B)).choose_spec
  change (D).point (combine A C .second) = _
  calc
    _ = (D).point (combine A C .first) := (same_order A C .second).trans (same_order A C .first).symm
    _ = (D).point (combine A B .first) := congrArg (leftFixed (S:=S) A) h
    _ = _ := (same_order A B .first).trans (same_order A B k).symm

private theorem gap_last (he : (E).point A = (E).point A') (Z : T.families hr) :
    (E).gap Z A = (E).gap Z A' := by
  change (E).value ((E).point Z ⊔ (E).point A) - (E).value ((E).point A) =
    (E).value ((E).point Z ⊔ (E).point A') - (E).value ((E).point A')
  rw [he]

end
end ZilberPink.Spectrum.Presentation.Small

namespace ZilberPink.Spectrum.Presentation.Small
noncomputable section
variable {α : Type*} {L : Ultrafilter α} {M : Scales (L : Filter α)}
    (T S : Small M) {R : ℝ} (hr : 0 < R)

abbrev shifted := (T.scale hr).shifted T.V hr (fun _ => rfl)

private theorem call_rep (A B : T.families hr) (r : ℝ) :
    (T.shifted hr).call ((T.calculus hr).point A) ((T.calculus hr).point B) r =
      (T.calculus hr).gap B (A.shift (R*r)) :=
  (T.scale hr).call_point T.V hr (fun _ => rfl) A B r

def tensor : (T.shifted hr).CallProduct (S.shifted hr) ((T.mul S).shifted hr) where
  map := product
  call_left y x z r := by
    obtain ⟨B,rfl⟩ := (S.calculus hr).point_surjective y
    obtain ⟨A,rfl⟩ := (T.calculus hr).point_surjective x
    obtain ⟨C,rfl⟩ := (T.calculus hr).point_surjective z
    rw [product_point A B .second,product_point C B .second,call_rep,call_rep]
    rw [←gap_last _ _ (shift_left A B _) _,gap_left]
  call_right x y z r := by
    obtain ⟨A,rfl⟩ := (T.calculus hr).point_surjective x
    obtain ⟨B,rfl⟩ := (S.calculus hr).point_surjective y
    obtain ⟨C,rfl⟩ := (S.calculus hr).point_surjective z
    rw [product_point A B .first,product_point A C .first,call_rep,call_rep]
    rw [←gap_last _ _ (shift_right A B _) _,gap_right]

end
end ZilberPink.Spectrum.Presentation.Small
