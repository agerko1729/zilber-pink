import ZilberPink.MixedCuspPiece

/-! # Deligne summands generate the two filtrations simultaneously -/

namespace ZilberPink.MixedFiltrations

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] (D : MixedFiltrations K E)
    {S : Submodule K E}

theorem front_le (j p : ℤ) (h : ∀ i ≤ j, ∀ q, p ≤ q → D.piece i q ≤ S) : D.front j p ≤ S := by
  have aux : ∀ i, i ≤ j → ∀ q, p ≤ q → D.front i q ≤ S := by
    refine D.weight_induction (P := fun i => i ≤ j → ∀ q, p ≤ q → D.front i q ≤ S)
      (fun i hi _ q _ => by simp [front,hi]) (fun i ih hi => ?_)
    refine D.hodge_induction (P := fun q => p ≤ q → D.front i q ≤ S)
      (fun q hq _ => by simp [front,hq]) (fun q iq hq => ?_)
    exact (D.front_split i q).trans (sup_le (sup_le (h i hi q hq) (iq (by omega))) (ih (by omega) _ hq))
  exact aux j le_rfl p le_rfl

theorem W_le (j : ℤ) (h : ∀ i ≤ j, ∀ q, D.piece i q ≤ S) : D.W j ≤ S := by
  obtain ⟨p,hp⟩ := D.first
  exact (show D.W j = D.front j p by simp [front,hp]).trans_le (D.front_le _ _ fun i hi q _ => h i hi q)

theorem generated (h : ∀ i q, D.piece i q ≤ S) : S = ⊤ := by
  obtain ⟨j,hj⟩ := D.high
  exact top_unique (hj.symm.trans_le (D.W_le j fun i _ q => h i q))

def cell (i : ℤ × ℤ) := D.piece i.1 i.2

def part (A : Set (ℤ × ℤ)) := ⨆ i ∈ A, D.cell i

theorem cell_le_part {i : ℤ × ℤ} {A : Set (ℤ × ℤ)} (hi : i ∈ A) : D.cell i ≤ D.part A :=
  le_iSup₂ (f := fun j (_ : j ∈ A) => D.cell j) i hi

theorem front_eq (j p : ℤ) : D.front j p = D.part {i | i.1 ≤ j ∧ p ≤ i.2} := by
  refine le_antisymm (D.front_le j p fun i hi q hq => D.cell_le_part (i := (i,q)) ⟨hi,hq⟩)
    (iSup₂_le fun i hi => ?_)
  exact inf_le_left.trans (inf_le_inf (D.inc hi.1) (D.decF hi.2))

theorem W_eq (j : ℤ) : D.W j = D.part {i | i.1 ≤ j} := by
  refine le_antisymm (D.W_le j fun i hi q => D.cell_le_part (i := (i,q)) hi)
    (iSup₂_le fun i hi => ?_)
  exact (inf_le_left.trans inf_le_left).trans (D.inc hi)

theorem F_eq (p : ℤ) : D.F p = D.part {i | p ≤ i.2} := by
  refine le_antisymm ?_ (iSup₂_le fun i hi => (inf_le_left.trans inf_le_right).trans (D.decF hi))
  obtain ⟨j,hj⟩ := D.high
  exact (show D.F p = D.front j p by simp [front,hj]).trans_le (D.front_le _ _ fun i _ q hq =>
    D.cell_le_part (i := (i,q)) hq)

end ZilberPink.MixedFiltrations
