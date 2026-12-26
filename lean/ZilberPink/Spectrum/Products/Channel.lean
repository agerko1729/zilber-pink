import ZilberPink.Spectrum.Products.Resource
import ZilberPink.Spectrum.Products.Restriction
import ZilberPink.Spectrum.Products.Sites

/-!
# Rows before and after transfer to the opposite hub

Decoding the first sector reads the specified rows in the
register basis. The other sector is the product of the
auxiliary rows with the opposite register. See §B4 of
OpenAI, *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Complement
open Matrix Adelic
noncomputable section
variable {κ I J L : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [Fintype I] [Fintype J] [Fintype L] {D E : κ → Type}
    [∀ j, Fintype (D j)] [∀ j, Fintype (E j)]

open Classical in
def labels (u : L ↪ ∀ j, D j) : Matrix L (∀ j, D j) ℂ :=
  fun l x => if x = u l then 1 else 0

variable (A : Matrix I L ℂ) (B : Matrix J (∀ j, E j) ℂ) (N : Matrix L (∀ j, D j) ℂ)

omit [Fintype I] [Nonempty κ] [DecidableEq κ] [∀ j, Fintype (D j)] in
@[simp] theorem labels_entry (u : L ↪ ∀ j, D j) (i : I) (l : L) :
    (A * labels u) i (u l) = A i l := by
  classical
  simp [labels,Matrix.mul_apply,mul_ite,u.injective.eq_iff]

open Classical in
def channelVal (r : I ⊕ J) (l : L) (w : ∀ j, Output D E j) : ℂ :=
  match r with
  | .inl i => if w = (fun _ => .inl ()) then A i l else 0
  | .inr j => ∑ z : ∀ k, E k × D k, if w = (fun k => .inr (z k)) then
      B j (fun k => (z k).1) * N l (fun k => (z k).2) else 0

def channel := box (Output D E) (channelVal A B N)

omit [Fintype I] [Fintype J] [Fintype L] in
theorem channel_left (r : I ⊕ J) (l : L) :
    channelVal A B N r l (fun _ => .inl ()) = (fromRows A 0) r l := by
  classical
  cases r <;> simp [channelVal,funext_iff]

omit [Fintype I] [Fintype J] [Fintype L] in
theorem channel_right (r : I ⊕ J) (l : L) (z : ∀ k, E k × D k) :
    channelVal A B N r l (fun k => .inr (z k)) =
      (fromRows 0 B) r (fun k => (z k).1) * N l (fun k => (z k).2) := by
  classical
  have he (y : ∀ k, E k × D k) : (fun k => (Sum.inr (z k) : Output D E k)) =
      (fun k => Sum.inr (y k)) ↔ z = y := by simp [funext_iff]
  cases r
  · simp [channelVal,funext_iff]
  simp [channelVal,he]

omit [Nonempty κ] [Fintype I] [Fintype J] [Fintype L] in
theorem channel_off (r : I ⊕ J) (l : L) (w : ∀ j, Output D E j)
    (hl : w ≠ fun _ => .inl ()) (hr : ∀ z : ∀ k, E k × D k, w ≠ fun k => .inr (z k)) :
    channelVal A B N r l w = 0 := by
  classical
  cases r <;> simp [channelVal,hl,hr]

def initial (u : L ↪ ∀ j, D j) :=
  Raw.tagRows D E (fromRows (A*labels u) (0 : Matrix J _ ℂ)) (fromRows 0 B)

end
end ZilberPink.Spectrum.Complement

/-!
## Evaluating the two-sector transfer on marked rows
-/

namespace ZilberPink.Spectrum.Complement
open Matrix Adelic
noncomputable section
variable {κ I J L : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [Fintype I] [Fintype J] [Fintype L] {D E : κ → Type}
    [∀ j, Fintype (D j)] [∀ j, Fintype (E j)]

variable (A : Matrix I L ℂ) (B : Matrix J (∀ j, E j) ℂ) (u : L ↪ ∀ j, D j) (b : ℂ)

theorem decode :
    (channel A (b • B) (labels u)).val =
      Operator.act (transfer u b) (front (initial A B u)).val := by
  classical
  let f : Index (I ⊕ J) Unit (Input D E) → ℂ := (front (initial A B u)).val
  funext y
  obtain ⟨⟨r,l,w⟩,rfl⟩ := (grid (I ⊕ J) L (Output D E)).surjective y
  change channelVal A (b • B) (labels u) r l w = Operator.act (transfer u b) f (pack r l w)
  by_cases h : w = fun _ => .inl ()
  · rw [h,channel_left]
    change _ = Operator.act (transfer u b) f (sent r l)
    rw [transfer_sent]
    change _ = initial A B u r (fun k => .inl (u l k))
    rw [initial,Raw.tagRows_inl]
    cases r <;> simp
  have h₀ : pack r l w ≠ sent r l := fun he =>
    h (congrArg (fun x => fun j => x (some (some j))) he)
  by_cases ht : ∃ z : ∀ k, E k, w = fun k => .inr (z k,u l k)
  · obtain ⟨z,hz⟩ := ht
    rw [hz,channel_right]
    change _ = Operator.act (transfer u b) f (append r l z (u l))
    rw [transfer_append]
    change _ = b * initial A B u r (fun k => .inr (z k))
    rw [initial,Raw.tagRows_inr]
    cases r <;> simp [labels]
  have h₁ (z : ∀ k, E k) : pack r l w ≠ append r l z (u l) := fun he =>
    ht ⟨z,congrArg (fun x => fun j => x (some (some j))) he⟩
  rw [transfer_off u b f (pack r l w) h₀ h₁]
  by_cases hv : ∃ z : ∀ k, E k × D k, w = fun k => .inr (z k)
  · obtain ⟨z,hz⟩ := hv
    have hn : (fun k => (z k).2) ≠ u l := by
      intro he
      exact ht ⟨fun k => (z k).1,by rw [←he,hz]⟩
    rw [hz,channel_right]
    simp [labels,hn]
  exact channel_off A _ _ r l w h (not_exists.mp hv)

end
end ZilberPink.Spectrum.Complement

/-!
## The local price of the two-sector transfer

Reflect the geometric family to estimate the resource at the
opposite hub. The original local evaluation prices both the
input and the output. See §B4 of OpenAI, *Adelic comparison
for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Complement
open Adelic.Operator Tensor
noncomputable section
variable (P : Presentation.Data) {I J L : Type} [Fintype I] [Fintype J] [Fintype L] [Nonempty L]
    {D E : P.κ → Type} [∀ j, Fintype (D j)] [∀ j, Fintype (E j)]
    (A : Matrix I L ℂ) (B : Matrix J (∀ j, E j) ℂ) (u : L ↪ ∀ j, D j)
    (T : Blocks u) (b : P.K) {a : ℝ}

local notation "C" => Config.of (sites P.h a)
local notation "price" => P.eval.complexPrice P.positive P.nonneg C P.place

theorem channel_bound (hb : ‖P.place.embedding b‖^2 * Fintype.card L ≤ 1) (ha : 0 < a) :
    price (channel A (P.place.embedding b • B) (labels u)) ≤
      price (front (initial A B u)) * Real.exp
        ((a + (∑ j, (P.h j)^2)/(2*a))*Real.log (Fintype.card L) +
          (∑ j, |P.h j|)*(Real.log (Fintype.card T.β) + Real.log 2)) := by
  let X := front (initial A B u)
  let Y := channel A (P.place.embedding b • B) (labels u)
  let M : Y.Index → X.Index → P.K := transfer u b
  have hY : Y.val = act (fun y x => P.place.embedding (M y x)) X.val := by
    have hm : (fun y x => P.place.embedding (M y x)) = transfer u (P.place.embedding b) :=
      funext fun y => funext fun x => transfer_map u b P.place.embedding y x
    rw [hm]
    exact decode A B u _
  have h := P.eval.complex_kernel_bound P.positive P.nonneg C P.place X Y M hY zero_le_one
    (transfer_bound u b P.place hb)
  rw [Real.one_rpow,mul_one] at h
  refine h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
    (P.eval.complex_nonneg P.positive P.nonneg C P.place X))
  have hc := transfer_price u b (fun i (_ : Unit) x => initial A B u i x)
    (channelVal A (P.place.embedding b • B) (labels u)) P.family P.nonneg P.pair P.h a
  have hr := T.resource_bound P.opposite.family P.opposite.nonneg P.opposite.pair P.h ha
  have he : P.opposite.family.prices ((Placement.plane P.h).config a) (ofRaw (resource u)) =
      P.family.prices ((Placement.plane P.h).config (-a)) (ofRaw (resource u)) :=
    congrArg (fun q => P.family.prices (Config.of q) (ofRaw (resource u))) (Placement.reflection_site P.h a)
  rw [he] at hr
  exact (hc.trans (add_le_add hr le_rfl)).trans_eq (by ring)

end
end ZilberPink.Spectrum.Complement
