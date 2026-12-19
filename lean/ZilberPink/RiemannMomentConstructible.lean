import ZilberPink.RiemannMomentExpressions

/-!
# Constructible coefficients for presentations with distinct points in every fiber
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Moments
open Coordinates
variable {n d m : ℕ}

open AffineTest
variable {I : Type} [Finite I]

private theorem all_scalar {p : (I → ℂ) → ℂ → Prop}
    (h : Test {x : I ⊕ Unit → ℂ | p (x ∘ Sum.inl) (x (Sum.inr ()))}) :
    Test {x | ∀ t, p x t} := by
  have hh := Test.for_all (P := fun x (y : Unit → ℂ) => p x (y ())) h
  convert hh using 1
  ext x
  exact ⟨fun h y => h _,fun h t => h (fun _ => t)⟩

private theorem some_rows {p : (I → ℂ) → Rows d n ℂ → Prop}
    (h : Test {x : I ⊕ (Fin d × Fin n) → ℂ | p (x ∘ Sum.inl) (fun i j => x (Sum.inr (i,j)))}) :
    Test {x | ∃ v, p x v} := by
  have hh := Test.for_some (P := fun x (y : Fin d × Fin n → ℂ) => p x (curry y)) h
  convert hh using 1
  ext x
  exact ⟨by rintro ⟨v,hv⟩; exact ⟨uncurry v,hv⟩,by rintro ⟨y,hy⟩; exact ⟨curry y,hy⟩⟩

theorem test_presents (a : Fin (width n m) → I) (t : I) (v : Fin d → Fin n → I) :
    Test {x | Presents (x ∘ a) (x t) (fun i j => x (v i j))} := by
  refine (test_distinct (fun i j => Expression.proj (v i j))).inter (Test.forall' fun b => ?_)
  apply all_scalar
  let w : I ⊕ Unit := Sum.inr ()
  exact Test.eq (expression_value (fun i => Expression.proj (Sum.inl (a i)))
    (Expression.proj (Sum.inl t)) (Expression.proj w) b)
    (expression_form (fun i j => Expression.proj (Sum.inl (v i j))) (Expression.proj w) b)

theorem test_good (P : Finset ℂ) : Test (Good (n := n) (m := m) d P) := by
  unfold Good
  apply all_scalar
  let I := Fin (width n m) ⊕ Unit
  let t : I := Sum.inr ()
  have h : Test {x : I → ℂ | ∃ u : Rows d n ℂ, Presents (x ∘ Sum.inl) (x t) u} :=
    some_rows (test_presents (Sum.inl ∘ Sum.inl) (Sum.inl t) (fun i j => Sum.inr (i,j)))
  have hp : Test {x : I → ℂ | ∃ z : ↥P, x t = z.val} :=
    Test.exists' fun j => Test.eq (Expression.proj t) (Expression.const j.val)
  convert hp.union h using 1
  ext x
  change (x t ∉ P → _) ↔ (∃ z : ↥P, x t = z.val) ∨ _
  by_cases hx : x t ∈ P
  · exact iff_of_true (fun h => (h hx).elim) (Or.inl ⟨⟨_,hx⟩,rfl⟩)
  exact ⟨fun h => Or.inr (h hx),fun h _ => h.resolve_left (by rintro ⟨z,he⟩; exact hx (he.symm ▸ z.property))⟩

end Moments

end
end ZilberPink.RiemannCover
