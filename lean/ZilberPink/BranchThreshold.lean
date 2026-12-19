import ZilberPink.BranchGraph

/-! # Generic orders from lexicographic upper thresholds -/

namespace ZilberPink.Coordinates.DomainQuotient

open ComplexGerms.LocalBranch Set Filter Function
open scoped Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {n d r k l p e : ℕ}
    {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {Γ : Subgroup (RationalChange r)} {D : Set (polarizedFrames w a Q)}
    {M : ProjectiveModel X n} {N : ProjectiveModel Y d}
    {u v : DomainQuotient Γ D} {x : X} {y : Y}

namespace BranchMap

def threshold (c n : ℕ) (P : Prop) : Prop := c + 1 ≤ n ∨ c ≤ n ∧ P

variable [IrreducibleSpace X] (P : BranchMap M Γ D p) (hs : M.Smooth) (b : X → ℕ)

include hs in
theorem genericOrders_of_threshold (h : ∀ c j, IsClosed {x | threshold c (b x) (P.OrderAtLeast j x)}) :
    P.GenericOrders := by
  classical
  intro Z
  have hex : ∃ c, ∃ x ∈ (Z : Set X), b x = c := by obtain ⟨x,hx⟩ := Z.isIrreducible.1;exact ⟨b x,x,hx,rfl⟩
  let c := Nat.find hex
  have hc (x) (hx : x ∈ (Z : Set X)) : c ≤ b x := Nat.find_min' hex ⟨x,hx,rfl⟩
  let A := fun j => {x | threshold c (b x) (P.OrderAtLeast j x)}
  have hn : ∃ j, ¬ (Z : Set X) ⊆ A j := by
    obtain ⟨x,hx,he⟩ := Nat.find_spec hex
    obtain ⟨L⟩ := hs.2.exists_local_plot x
    obtain ⟨j,hj⟩ := P.finite_order L
    exact ⟨j,fun h => (h hx).elim (fun hh => by omega) (fun hh => hj hh.2)⟩
  have h₀ : Nat.find hn ≠ 0 := by
    intro he
    have hh := Nat.find_spec hn
    rw [he] at hh
    exact hh (fun x hx => .inr ⟨hc x hx,P.order_zero⟩)
  let j := Nat.find hn - 1
  have hj : j + 1 = Nat.find hn := by omega
  have hu : (Z : Set X) ⊆ A j := not_not.mp (Nat.find_min hn (show j < Nat.find hn by omega))
  refine ⟨j,A (Nat.find hn),h _ _,Nat.find_spec hn,fun x hx => ?_⟩
  rw [← hj] at hx
  rcases hu hx.1 with h | h
  · exact (hx.2 (.inl h)).elim
  exact ⟨h.2,fun hn => hx.2 (.inr ⟨h.1,hn⟩)⟩

end BranchMap
end ZilberPink.Coordinates.DomainQuotient
