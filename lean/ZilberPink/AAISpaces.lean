import ZilberPink.AAIProduct

/-!
# Hodge pieces and filtrations of a block frame
-/

namespace ZilberPink.Coordinates.DirectImage

open Set Segre

variable {q r : ℕ} (a : Fin r → ℤ) (B : Fin q → Mat r) (v : Vec (q*r))

def labels (q : ℕ) := join (fun _ : Fin q => a)

@[simp] theorem labels_index (i : Fin q) (j : Fin r) : labels a q (index i j) = a j := join_index ..

theorem mem_columnSpace (I : Set ℤ) :
    v ∈ columnSpace (diag B) (labels a q ⁻¹' I) ↔ ∀ i, slot v i ∈ columnSpace (B i) (a ⁻¹' I) := by
  constructor
  · rintro ⟨u, hu, rfl⟩ i
    refine ⟨slot u i, fun j hj => hu _ ?_, (slot_diag B u i).symm⟩
    simpa only [mem_preimage, labels_index] using hj
  intro h
  choose u hu he using h
  refine ⟨join u, ?_, slot_ext fun i => ?_⟩
  · intro z hz
    obtain ⟨i,j,rfl⟩ := all_index z
    rw [join_index]
    exact hu i j (by simpa only [mem_preimage, labels_index] using hz)
  rw [slot_diag, slot_join, he]

theorem mem_piece (p : ℤ) :
    v ∈ piece (labels a q) (diag B) p ↔ ∀ i, slot v i ∈ piece a (B i) p :=
  mem_columnSpace a B v {p}

theorem mem_step (p : ℤ) :
    v ∈ step (labels a q) (diag B) p ↔ ∀ i, slot v i ∈ step a (B i) p :=
  mem_columnSpace a B v (Ici p)

theorem pairing_diag (Q : Fin q → Block r ℚ) (u : Vec (q*r)) :
    pairing (diag Q) v u = ∑ i, pairing (Q i) (slot v i) (slot u i) := by
  unfold pairing
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (∑ l, (diag Q (index i j) (index l k) : ℂ) * v (index i j) * u (index l k)) = _
  rw [Finset.sum_eq_single i]
  · simp only [diag_apply, if_true, slot]
  · intro l _ h
    rw [diag_apply, if_neg h.symm, Rat.cast_zero, zero_mul, zero_mul]
  simp

end ZilberPink.Coordinates.DirectImage
