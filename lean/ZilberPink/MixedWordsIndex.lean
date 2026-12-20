import ZilberPink.FrickeRecursion
import Mathlib.Tactic.Group

/-!
# Three generators for the subgroup preserving two exchanged blocks
-/

namespace ZilberPink.Fuchsian.MixedWords

open Set
variable {G : Type*} [Group G] {a b : G}

def U (a : G) := (a*a)⁻¹
def B (a b : G) := a*b
def C (a b : G) := a*(a*b)*a⁻¹

def evenPart (a b : G) := Subgroup.closure ({U a,C a b,B a b} : Set G)

theorem evenPart_le {S : Subgroup G} (ha : U a ∈ S) (hb : B a b ∈ S) (hc : C a b ∈ S) :
    evenPart a b ≤ S := by
  apply (Subgroup.closure_le _).mpr
  rintro _ (rfl|rfl|rfl) <;> assumption

theorem even_or_translate (h : Subgroup.closure ({a,b} : Set G) = ⊤) (g : G) :
    g ∈ evenPart a b ∨ a*g ∈ evenPart a b := by
  let S := evenPart a b
  let P := fun g => g ∈ S ∨ a*g ∈ S
  have hu : U a ∈ S := Subgroup.subset_closure (by simp)
  have hb : B a b ∈ S := Subgroup.subset_closure (by simp)
  have hc : C a b ∈ S := Subgroup.subset_closure (by simp)
  have ha : a*a ∈ S := S.inv_mem_iff.mp hu
  have h₁ (v) (hv : P v) : P (a*v) := by
    rcases hv with hv|hv
    · right; rw [← mul_assoc]; exact S.mul_mem ha hv
    exact Or.inl hv
  have h₂ (v) (hv : P v) : P (a⁻¹*v) := by
    rcases hv with hv|hv
    · right; rwa [mul_inv_cancel_left]
    left
    rw [show a⁻¹*v = U a*(a*v) by unfold U;group]
    exact S.mul_mem hu hv
  have h₃ (v) (hv : P v) : P (B a b*v) := by
    rcases hv with hv|hv
    · exact Or.inl (S.mul_mem hb hv)
    right
    rw [show a*(B a b*v) = C a b*(a*v) by unfold B C;group]
    exact S.mul_mem hc hv
  have h₄ (v) (hv : P v) : P ((B a b)⁻¹*v) := by
    rcases hv with hv|hv
    · exact Or.inl (S.mul_mem (S.inv_mem hb) hv)
    right
    rw [show a*((B a b)⁻¹*v) = (C a b)⁻¹*(a*v) by unfold B C;group]
    exact S.mul_mem (S.inv_mem hc) hv
  have hg : g ∈ Subgroup.closure ({a,b} : Set G) := by rw [h];trivial
  refine Subgroup.closure_induction_left (p:=fun g _ => P g) (.inl S.one_mem) ?_ ?_ hg
  · rintro x (rfl|he) y _ hy
    · exact h₁ y hy
    change x = b at he
    subst x
    rw [show b*y = a⁻¹*(B a b*y) by unfold B;group]
    exact h₂ _ (h₃ y hy)
  rintro x (rfl|he) y _ hy
  · exact h₂ y hy
  change x = b at he
  subst x
  rw [show b⁻¹*y = (B a b)⁻¹*(a*y) by unfold B;group]
  exact h₄ _ (h₁ y hy)

theorem rotate (h : Subgroup.closure ({a,b} : Set G) = ⊤) :
    Subgroup.closure ({b,(a*b)⁻¹} : Set G) = ⊤ := by
  let S := Subgroup.closure ({b,(a*b)⁻¹} : Set G)
  have hb : b ∈ S := Subgroup.subset_closure (by simp)
  have hab : (a*b)⁻¹ ∈ S := Subgroup.subset_closure (by simp)
  have ha : a ∈ S := by
    rw [show a = (a*b)*b⁻¹ by group]
    exact S.mul_mem (S.inv_mem_iff.mp hab) (S.inv_mem hb)
  rw [eq_top_iff,← h]
  exact (Subgroup.closure_le _).mpr (by rintro _ (rfl|rfl) <;> assumption)

end ZilberPink.Fuchsian.MixedWords
