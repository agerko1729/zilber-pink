import ZilberPink.Spectrum.Products.ProductFrame

/-!
# Deleting parts of two strips with fixed intersection

Approximate submodularity suffices. Deleting elements from
one side costs one copy of the submodularity error.
-/

namespace ZilberPink.Spectrum.Complement
open Finset
variable {α : Type*} [DecidableEq α]

def stripGap (f : Finset α → ℝ) (s t : Finset α) := f s + f t - f (s ∩ t) - f (s ∪ t)

theorem stripGap_comm (f : Finset α → ℝ) (s t : Finset α) :
    stripGap f s t = stripGap f t s := by
  simp only [stripGap,inter_comm s t,union_comm s t,add_comm (f s)]

theorem deletion (f : Finset α → ℝ) (e : ℝ)
    (hf : ∀ s t, f (s ∪ t) + f (s ∩ t) ≤ f s + f t + e)
    {s t S T : Finset α} (hs : s ⊆ S) (ht : t ⊆ T) (he : s ∩ t = S ∩ T) :
    |stripGap f s t| ≤ |stripGap f S T| + 2*e := by
  have hn : 0 ≤ e := by simpa using hf s s
  have ha : (s ∪ t) ∩ S = s := by
    ext i
    have h := congrArg (fun u => i ∈ u) he
    simp only [mem_union,mem_inter] at h ⊢
    grind
  have hb : (S ∪ t) ∩ T = t := by
    ext i
    have h := congrArg (fun u => i ∈ u) he
    simp only [mem_union,mem_inter] at h ⊢
    grind
  have hc : (s ∪ t) ∪ S = S ∪ t := by
    ext i
    simp only [mem_union]
    grind
  have hd : (S ∪ t) ∪ T = S ∪ T := by
    ext i
    simp only [mem_union]
    grind
  have h₁ := hf (s ∪ t) S
  have h₂ := hf (S ∪ t) T
  rw [ha,hc] at h₁
  rw [hb,hd] at h₂
  have h₃ : stripGap f s t ≤ stripGap f S T + 2*e := by
    unfold stripGap
    rw [he]
    linarith only [h₁,h₂]
  have h₄ : -e ≤ stripGap f s t := by
    unfold stripGap
    linarith only [hf s t]
  exact abs_le.mpr ⟨by linarith only [h₄,hn,abs_nonneg (stripGap f S T)],
    h₃.trans (add_le_add_left (le_abs_self _) _)⟩

end ZilberPink.Spectrum.Complement

/-!
## The gap for perpendicular strips in a product of wire frames

Use the complementary rows at the opposite hub twice, taking
differences against the whole register to cancel determinants.
The missing rectangle is again a product on the opposite hub.
See §B5 of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*.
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

private theorem card_outside {W : Type} [Fintype W] [DecidableEq W] (s : Finset W) :
    ((sᶜ).card:ℝ) = Fintype.card W - (s.card:ℝ) := by
  rw [Finset.card_compl,Nat.cast_sub (Finset.card_le_univ s)]

def stripError := 2*(m*n)*(P.allowance (Fintype.card Q.T.β) +
  P.allowance (Fintype.card R.T.β) + P.allowance (Fintype.card (Q.product R).T.β))

theorem rectangle (s : Finset U) (t : Finset V) :
    f (s ×ˢ t) = t.card * g s + s.card * h t := by
  rw [Q.product_rows R,P.slice_rectangle _ _ Q.full R.full]

theorem strip_bound (s : Finset U) (t : Finset V) :
    |stripGap f (s ×ˢ univ) (univ ×ˢ t)| ≤ P.stripError Q R := by
  let A := s ×ˢ (univ : Finset V)
  let B := (univ : Finset U) ×ˢ t
  have hi : A ∩ B = s ×ˢ t := by ext; simp [A,B]
  have hc : (A ∪ B)ᶜ = sᶜ ×ˢ tᶜ := by ext; simp [A,B]
  let x := g s - g univ - P.opposite.slice Q.dual sᶜ
  let y := h t - h univ - P.opposite.slice R.dual tᶜ
  let z := f (A ∪ B) - f univ - P.opposite.slice (Q.product R).dual (A ∪ B)ᶜ
  have hx := P.slice_missing Q s
  have hy := P.slice_missing R t
  have hz := P.slice_missing (Q.product R) (A ∪ B)
  have he : stripGap f A B = (tᶜ).card*x + (sᶜ).card*y - z := by
    unfold stripGap x y z
    erw [hi,hc,Q.product_dual R,P.opposite.slice_rectangle _ _ Q.dual_full R.dual_full sᶜ tᶜ]
    have hu : (univ : Finset (U × V)) = univ ×ˢ univ := by ext; simp
    unfold A B
    rw [hu,P.rectangle,P.rectangle,P.rectangle,P.rectangle,card_outside s,card_outside t]
    simp only [card_univ]
    ring
  change |stripGap f A B| ≤ _
  rw [he]
  have hb : ((tᶜ).card:ℝ) ≤ n := by exact_mod_cast card_le_univ tᶜ
  have ha : ((sᶜ).card:ℝ) ≤ m := by exact_mod_cast card_le_univ sᶜ
  have h₁ := mul_le_mul hb hx (abs_nonneg _) (Nat.cast_nonneg (α:=ℝ) _)
  have h₂ := mul_le_mul ha hy (abs_nonneg _) (Nat.cast_nonneg (α:=ℝ) _)
  refine (abs_sub _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ (tᶜ).card),
    abs_of_nonneg (by positivity : (0:ℝ) ≤ (sᶜ).card)]
  refine (add_le_add (add_le_add h₁ h₂) hz).trans_eq ?_
  simp only [stripError,Fintype.card_prod,Nat.cast_mul]
  ring

end
end ZilberPink.Spectrum.Presentation.Data

/-!
## The two orders of imposing equations

Processing one register first imposes its equations even on
slots later discarded in the other. Two strip gaps measure
the change from the rectangular volume formula. See §B5 of
OpenAI, *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Complement
open Finset
variable {U V : Type*} [DecidableEq U] [DecidableEq V]

theorem overlap {s S : Finset U} {t T : Finset V} (hs : s ⊆ S) (ht : t ⊆ T) :
    (s ×ˢ T) ∩ (S ×ˢ t) = s ×ˢ t := by
  ext x
  simp only [mem_inter,mem_product]
  exact ⟨fun h => ⟨h.1.1,h.2.2⟩,fun h => ⟨⟨h.1,ht h.2⟩,hs h.1,h.2⟩⟩

inductive Order where
  | minimal
  | first
  | second
  deriving DecidableEq

variable [Fintype U] [Fintype V] (s i : Finset U) (t j : Finset V)

def imposed : Order → Finset (U × V)
  | .minimal => s ×ˢ (t ∪ j) ∪ (s ∪ i) ×ˢ t
  | .first => s ×ˢ univ ∪ (s ∪ i) ×ˢ t
  | .second => s ×ˢ (t ∪ j) ∪ univ ×ˢ t

theorem imposed_min (k : Order) : imposed s i t j .minimal ⊆ imposed s i t j k := by
  intro x hx
  cases k <;> simp only [imposed,mem_union,mem_product,mem_univ] at hx ⊢ <;> tauto

theorem imposed_disjoint (hs : Disjoint s i) (ht : Disjoint t j) (k : Order) :
    Disjoint (imposed s i t j k) (i ×ˢ j) := by
  refine disjoint_left.mpr fun x hx hy => ?_
  have h₁ : x.1 ∉ s := disjoint_left.mp hs.symm (mem_product.mp hy).1
  have h₂ : x.2 ∉ t := disjoint_left.mp ht.symm (mem_product.mp hy).2
  cases k <;> simp [imposed,h₁,h₂] at hx

def conditional (f : Finset (U × V) → ℝ) (k : Order) :=
  f (imposed s i t j k ∪ i ×ˢ j) - f (imposed s i t j k)

theorem conditional_rectangle (f : Finset (U × V) → ℝ) (e : ℝ)
    (hf : ∀ s S t T, s ⊆ S → t ⊆ T → |stripGap f (s ×ˢ T) (S ×ˢ t)| ≤ e) (k : Order) :
    |conditional s i t j f k -
      (f ((s ∪ i) ×ˢ (t ∪ j)) - f (s ×ˢ (t ∪ j)) - f ((s ∪ i) ×ˢ t) + f (s ×ˢ t))| ≤ 2*e := by
  let S := s ∪ i
  let T := t ∪ j
  let d := f (S ×ˢ T) - f (s ×ˢ T) - f (S ×ˢ t) + f (s ×ˢ t)
  have hs : s ⊆ S := subset_union_left
  have ht : t ⊆ T := subset_union_left
  have diff {x y z : ℝ} (hx : |x| ≤ e) (hy : |y| ≤ e) (he : z = x - y) : |z| ≤ 2*e := by
    rw [he,two_mul]
    exact (abs_sub _ _).trans (add_le_add hx hy)
  have first (A : Finset V) (ha : T ⊆ A) :
      |f (s ×ˢ A ∪ S ×ˢ t ∪ i ×ˢ j) - f (s ×ˢ A ∪ S ×ˢ t) - d| ≤ 2*e := by
    have he : s ×ˢ A ∪ S ×ˢ t ∪ i ×ˢ j = s ×ˢ A ∪ S ×ˢ T := by
      ext x
      simp only [S,T,mem_union,mem_product]
      have h : x.2 ∈ j → x.2 ∈ A := fun h => ha (mem_union_right _ h)
      tauto
    refine diff (hf s S t A hs (ht.trans ha)) (hf s S T A hs ha) ?_
    rw [he,stripGap,stripGap,overlap hs (ht.trans ha),overlap hs ha]
    unfold d
    ring
  cases k with
  | minimal => exact first T Subset.rfl
  | first => exact first univ (subset_univ T)
  | second =>
    change |f (s ×ˢ T ∪ univ ×ˢ t ∪ i ×ˢ j) - f (s ×ˢ T ∪ univ ×ˢ t) - d| ≤ 2*e
    have he : s ×ˢ T ∪ univ ×ˢ t ∪ i ×ˢ j = S ×ˢ T ∪ univ ×ˢ t := by
      ext x
      simp only [S,T,mem_union,mem_product,mem_univ]
      tauto
    refine diff (hf s univ t T (subset_univ s) ht) (hf S univ t T (subset_univ S) ht) ?_
    rw [he,stripGap,stripGap,overlap (subset_univ s) ht,overlap (subset_univ S) ht]
    unfold d
    ring

end ZilberPink.Spectrum.Complement
