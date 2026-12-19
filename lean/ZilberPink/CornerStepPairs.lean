import ZilberPink.CornerStepMatch
import ZilberPink.CornerStepMass

/-! # Choosing and matching a frame for each of two complementary steps -/

namespace ZilberPink.Coordinates.JointCusp.Corner

open Module Matrix WeightEstimate
noncomputable section

variable {r : ℕ} {B : Mat r} {a : Fin r → ℤ} {p w : ℤ}

structure Pick (a : Fin r → ℤ) (p : ℤ) (B : Mat r) where
  c : Basis (Fin r) ℂ (Vec r)
  s : Finset (Fin r)
  e : Equiv.Perm (Fin r)
  space : stepSpace a B p = block c s
  matched : ∀ i, e i ∈ s ↔ p ≤ a i

theorem pick_of_step {c : Basis (Fin r) ℂ (Vec r)} {s : Finset (Fin r)} (hd : B.det ≠ 0)
    (hs : stepSpace a B p = block c s) : ∃ P : Pick a p B, P.c = c := by
  obtain ⟨e,he⟩ := exists_match hd hs
  exact ⟨⟨c,s,e,hs,he⟩,rfl⟩

variable (P : Pick a p B)

theorem Pick.forbid {i j : Fin r} (hi : ¬p ≤ a i) (hj : p ≤ a j) : P.c.coord (P.e i) (B.col j) = 0 := by
  refine (mem_block _ _ _).mp ?_ _ (mt (P.matched i).mp hi)
  rw [← P.space]
  exact piece_le_step hj (column_in_piece a B j)

theorem Pick.expand {j : Fin r} (hj : p ≤ a j) :
    ∑ i, (if p ≤ a i then P.c.coord (P.e i) (B.col j) else 0) • P.c (P.e i) = B.col j := by
  have he (i) : (if p ≤ a i then P.c.coord (P.e i) (B.col j) else 0) = P.c.coord (P.e i) (B.col j) := by
    split
    · rfl
    exact (P.forbid ‹_› hj).symm
  simp only [he]
  exact (Equiv.sum_comp P.e (fun i => P.c.repr (B.col j) i • P.c i)).trans (P.c.sum_repr _)

variable (Q : Pick a (w+1-p) B) (τ : Equiv.Perm (Fin r)) (hτ : ∀ i, a (τ i) = w-a i)

def mixed (L : Mat r) : Mat r := fun i j =>
  if p ≤ a i then (if p ≤ a j then P.c.coord (P.e i) (L.col j) else 0)
  else (if p ≤ a j then 0 else star (Q.c.coord (Q.e (τ i)) (L.col (τ j))))

def chosen {α : Type*} (m n : Fin r → α) (i : Fin r) : α :=
  if p ≤ a i then m (P.e i) else n (Q.e (τ i))

def exponent {N : Mat r} (D : Chains N) (w : ℤ) (a : Fin r → ℤ) (p : ℤ) (B : Mat r) :=
  D.mass (stepSpace a B p) + D.mass (stepSpace a B (w+1-p))

include hτ in
theorem chosen_sum {N : Mat r} (D : Chains N) {m n : Fin r → ℤ}
    (hm : Filtered.AdaptedBasis P.c D.level m) (hn : Filtered.AdaptedBasis Q.c D.level n) :
    ∑ i, chosen P Q τ m n i = exponent D w a p B := by
  rw [exponent,P.space,Q.space,D.block_mass hm,D.block_mass hn]
  have he (i) : (τ.trans Q.e) i ∈ Q.s ↔ ¬p ≤ a i := by
    rw [Equiv.trans_apply,Q.matched,hτ]
    omega
  rw [← sum_match _ P.e P.matched m,← sum_match _ _ he n,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : p ≤ a i <;> simp [chosen,hi]

end
end ZilberPink.Coordinates.JointCusp.Corner
