import ZilberPink.Spectrum.Products.Condition
import ZilberPink.Spectrum.Products.Strips
import ZilberPink.Spectrum.Products.Subsets

/-!
# Interchanging subquotients at finite scale

Both orders and the minimal equations have the same conditional
volume up to a uniform error. The bound is independent of the two
matrices and of the equation and output subsets. See §B5 of OpenAI,
*Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation.Data
open Complement Finset
noncomputable section
variable (P : Data) {D E : P.κ → Type} [∀ j, Fintype (D j)] [∀ j, Fintype (E j)]
    {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (Q : Frame D U) (R : Frame E V)
local notation "f" => P.slice (Frame.rows (Q.product R))
local notation "g" => P.slice Q.rows
local notation "h" => P.slice R.rows
local notation "m" => (Fintype.card U : ℝ)
local notation "n" => (Fintype.card V : ℝ)

local notation "b" => P.allowance (Fintype.card Q.T.β) + P.allowance (Fintype.card R.T.β)

theorem partial_strip (s S : Finset U) (t T : Finset V) (hs : s ⊆ S) (ht : t ⊆ T) :
    |stripGap f (s ×ˢ T) (S ×ˢ t)| ≤ 12*(m*n)*b := by
  have h₁ : s ×ˢ T ⊆ s ×ˢ (univ : Finset V) := by intro x hx; simpa using (mem_product.mp hx).1
  have h₂ : S ×ˢ t ⊆ (univ : Finset U) ×ˢ t := by intro x hx; simpa using (mem_product.mp hx).2
  have h₃ := (overlap hs ht).trans (overlap (subset_univ s) (subset_univ t)).symm
  have h₄ := deletion f _ (P.slice_submod _ (Q.product R).full) h₁ h₂ h₃
  have hp : P.allowance (Fintype.card (Q.product R).T.β) ≤ b := by
    change P.allowance (Fintype.card (Q.T.β × R.T.β)) ≤ b
    rw [Fintype.card_prod]
    exact P.allowance_mul _ _
  have hh : P.τ + (∑ j, |P.h j|) ≤ b :=
    (P.height_le_allowance _).trans (le_add_of_nonneg_right (P.allowance_nonneg _))
  have hc : 0 ≤ m*n := by positivity
  have hk := P.strip_bound Q R s t
  unfold stripError at hk
  rw [Fintype.card_prod,Nat.cast_mul] at h₄
  linarith only [h₄,hk,mul_le_mul_of_nonneg_left hp hc,mul_le_mul_of_nonneg_left hh hc]

def productTarget (s i : Finset U) (t j : Finset V) :=
  j.card * (g (s ∪ i) - g s) + i.card * (h (t ∪ j) - h t)

theorem conditional_bound (s i : Finset U) (t j : Finset V)
    (hs : Disjoint s i) (ht : Disjoint t j) (k : Complement.Order) :
    |conditional s i t j f k - P.productTarget Q R s i t j| ≤
      24*(Fintype.card (U × V):ℝ)*b := by
  have he := conditional_rectangle s i t j f _ (P.partial_strip Q R) k
  have hr : f ((s ∪ i) ×ˢ (t ∪ j)) - f (s ×ˢ (t ∪ j)) - f ((s ∪ i) ×ˢ t) + f (s ×ˢ t) =
      P.productTarget Q R s i t j := by
    simp only [rectangle,productTarget,card_union_of_disjoint hs,card_union_of_disjoint ht,Nat.cast_add]
    ring
  rw [hr] at he
  rw [Fintype.card_prod,Nat.cast_mul]
  exact he.trans_eq (by ring)

end
end ZilberPink.Spectrum.Presentation.Data

/-!
## Sequential equations in a product frame

The first equations hold on every slot of the untouched register.
Invertibility identifies this condition with vanishing on an entire
strip in the product basis. Both orders read the same outputs.
See §B5 of OpenAI, *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Complement.Frame
open Matrix Finset
noncomputable section
variable {κ U V : Type} {D E : κ → Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (Q : Frame D U) (R : Frame E V) (z : U × V → ℂ)

def column (a : U) (b : V) := Q.G.mulVec (fun x => z (x,b)) a
def row (b : V) (a : U) := R.G.mulVec (fun y => z (a,y)) b
def mixed := (Q.product R).G.mulVec z

theorem mixed_first (a : U) (b : V) : Q.mixed R z (a,b) = R.G.mulVec (Q.column z a) b := by
  change ∑ p : U × V, Q.G a p.1 * R.G b p.2 * z p =
    ∑ y, R.G b y * ∑ x, Q.G a x * z (x,y)
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp only [Finset.mul_sum,mul_assoc,mul_left_comm]

theorem mixed_second (a : U) (b : V) : Q.mixed R z (a,b) = Q.G.mulVec (R.row z b) a := by
  change ∑ p : U × V, Q.G a p.1 * R.G b p.2 * z p =
    ∑ x, Q.G a x * ∑ y, R.G b y * z (x,y)
  rw [Fintype.sum_prod_type]
  simp only [Finset.mul_sum,mul_assoc]

private theorem zero_iff (x : U → ℂ) : (∀ a, Q.G.mulVec x a = 0) ↔ ∀ a, x a = 0 := by
  have hi := mulVec_injective_of_isUnit ((isUnit_iff_isUnit_det Q.G).mpr (isUnit_iff_ne_zero.mpr Q.det))
  simpa [funext_iff] using hi.eq_iff (a:=x) (b:=0)

variable (s i : Finset U) (t j : Finset V)

theorem imposed_first :
    (∀ p : ↥(imposed s i t j .first), Q.mixed R z p = 0) ↔
      (∀ a ∈ s, ∀ b, Q.column z a b = 0) ∧ (∀ a ∈ i, ∀ b ∈ t, R.G.mulVec (Q.column z a) b = 0) := by
  simp only [Subtype.forall,Prod.forall,imposed,mem_union,mem_product,mem_univ,and_true,mixed_first]
  simp_rw [← R.zero_iff (Q.column z _)]
  grind

theorem imposed_second :
    (∀ p : ↥(imposed s i t j .second), Q.mixed R z p = 0) ↔
      (∀ b ∈ t, ∀ a, R.row z b a = 0) ∧ (∀ b ∈ j, ∀ a ∈ s, Q.G.mulVec (R.row z b) a = 0) := by
  simp only [Subtype.forall,Prod.forall,imposed,mem_union,mem_product,mem_univ,true_and,mixed_second]
  simp_rw [← Q.zero_iff (R.row z _)]
  grind

end
end ZilberPink.Spectrum.Complement.Frame

/-!
## Interchange of two coordinate subquotients on wire frames

At the product scale the two orders and the minimal equations
define a single point of the presentation quotient. The proof
uses the actual coordinate inclusions as well as the volume
comparison. See §B5 of OpenAI, *Adelic comparison for tensors
and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation.Scales
open Complement Filter Finset
open scoped Topology
noncomputable section
variable {α : Type*} {l : Filter α} (M : Scales l)
    {U V : α → Type} [∀ a, Fintype (U a)] [∀ a, DecidableEq (U a)]
    [∀ a, Fintype (V a)] [∀ a, DecidableEq (V a)]
    {D E : ∀ a, (M.P a).κ → Type} [∀ a j, Fintype (D a j)] [∀ a j, Fintype (E a j)]
    (Q : ∀ a, Frame (D a) (U a)) (R : ∀ a, Frame (E a) (V a))
    (s i : ∀ a, Finset (U a)) (t j : ∀ a, Finset (V a))
    (hs : ∀ a, Disjoint (s a) (i a)) (ht : ∀ a, Disjoint (t a) (j a))
    {C : ℝ} (hc : ∀ᶠ a in l, (Fintype.card (U a × V a):ℝ) ≤ C*M.s a)
    (hQ : Tendsto (fun a => (M.P a).allowance (Fintype.card (Q a).T.β)) l (𝓝 0))
    (hR : Tendsto (fun a => (M.P a).allowance (Fintype.card (R a).T.β)) l (𝓝 0))

include hs ht hc hQ hR in
theorem interchange_limit (k : Complement.Order) :
    Tendsto (fun a => (conditional (s a) (i a) (t a) (j a)
      ((M.P a).slice ((Q a).product (R a)).rows) k -
        (M.P a).productTarget (Q a) (R a) (s a) (i a) (t a) (j a))/M.s a) l (𝓝 0) := by
  have he := (hQ.add hR).const_mul (24*C)
  rw [add_zero,mul_zero] at he
  refine squeeze_zero_norm' ?_ he
  filter_upwards [hc] with a ha
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (M.pos a),div_le_iff₀ (M.pos a)]
  refine ((M.P a).conditional_bound (Q a) (R a) (s a) (i a) (t a) (j a) (hs a) (ht a) k).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 24))
    (add_nonneg ((M.P a).allowance_nonneg _) ((M.P a).allowance_nonneg _))).trans_eq ?_
  ring

abbrev frameProduct := M.singleRows (fun a => labels ((Q a).product (R a)).u)
  (fun a => labels_full ((Q a).product (R a)).u)

def inOrder (k : Complement.Order) :
    Family (M.frameProduct Q R) (fun a => ↥(i a ×ˢ j a)) :=
  (M.frameProduct Q R).condition (fun _ => ())
    (fun a => ((Q a).product (R a)).G) (fun a => ((Q a).product (R a)).det) hc
    (fun a => imposed (s a) (i a) (t a) (j a) k)
    (fun a => i a ×ˢ j a) (fun a => imposed_disjoint _ _ _ _ (hs a) (ht a) k)

include hQ hR in
theorem interchange_value (k : Complement.Order) :
    (M.inOrder Q R s i t j hs ht hc k).value =
      Asymptotic.mk l (fun a => (M.P a).productTarget (Q a) (R a) (s a) (i a) (t a) (j a)/M.s a) := by
  apply (Asymptotic.mk_eq _ _ _).mpr
  have h := M.interchange_limit Q R s i t j hs ht hc hQ hR k
  have he (a : α) : (M.inOrder Q R s i t j hs ht hc k).original a =
      conditional (s a) (i a) (t a) (j a) ((M.P a).slice ((Q a).product (R a)).rows) k / M.s a :=
    congrArg (· / M.s a) (((M.frameProduct Q R).P a).original_condition ()
      ((Q a).product (R a)).G ((Q a).product (R a)).det
      (imposed (s a) (i a) (t a) (j a) k) (i a ×ˢ j a) (imposed_disjoint _ _ _ _ (hs a) (ht a) k))
  simp_rw [he]
  simp only [sub_div] at h
  exact h

include hQ hR in
theorem interchange (k k' : Complement.Order) :
    ((M.frameProduct Q R).calculus _).point (M.inOrder Q R s i t j hs ht hc k) =
      ((M.frameProduct Q R).calculus _).point (M.inOrder Q R s i t j hs ht hc k') := by
  have same (r : Complement.Order) :
      ((M.frameProduct Q R).calculus _).point (M.inOrder Q R s i t j hs ht hc .minimal) =
        ((M.frameProduct Q R).calculus _).point (M.inOrder Q R s i t j hs ht hc r) := by
    apply condition_eq
    · exact Eventually.of_forall fun a => imposed_min (s a) (i a) (t a) (j a) r
    have h := (M.interchange_limit Q R s i t j hs ht hc hQ hR .minimal).sub
      (M.interchange_limit Q R s i t j hs ht hc hQ hR r)
    simp only [sub_self,←sub_div,sub_sub_sub_cancel_right] at h
    exact h
  exact (same k).symm.trans (same k')

end
end ZilberPink.Spectrum.Presentation.Scales
