import ZilberPink.BelyiDegree

/-!
# Lowering the degrees of a finite set together with the branch values

Mapping by the minimal polynomial of one point lowers its degree
to one. Critical values have smaller degree than the chosen
polynomial and the other images have degree at most that of
their preimages.
-/

namespace ZilberPink.Belyi

open Function Set Polynomial
noncomputable section

private theorem lower {n : ℕ} (hn : 0 < n) (k : ℕ) (S : Finset ℂ) (hs : S.card ≤ k)
    (hd : (S : Set ℂ) ⊆ bounded (n+1)) :
    ∃ p : Poly, Pass p ((S : Set ℂ) ∪ bounded n) (bounded n) := by
  classical
  induction k generalizing S with
  | zero =>
    have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hs)
    subst S
    exact ⟨X,identity (by simp)⟩
  | succ k ih =>
    by_cases hh : S.Nonempty
    swap
    · rw [Finset.not_nonempty_iff_eq_empty.mp hh]
      exact ⟨X,identity (by simp)⟩
    obtain ⟨x,hx⟩ := hh
    let p := minpoly ℚ x
    have hp : 0 < p.natDegree := minpoly.natDegree_pos (hd hx).1
    let T := (S.erase x).image (value p)
    have ht : T.card ≤ k := by
      have he := Finset.card_erase_lt_of_mem hx
      exact Finset.card_image_le.trans (by omega)
    obtain ⟨q,hq⟩ := ih T ht (by
      intro y hy
      obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
      exact bounded_aeval p (hd (Finset.mem_of_mem_erase hz)))
    refine ⟨q.comp p,Pass.comp ?_ hq⟩
    refine ⟨hp,?_⟩
    rintro _ ⟨y,((hy | hy) | hy),rfl⟩
    · by_cases he : y = x
      · right
        rw [he,value,show aeval x p = 0 from minpoly.aeval ℚ x]
        exact bounded_zero hn
      exact Or.inl (Finset.mem_image_of_mem _ (Finset.mem_erase.mpr ⟨he,hy⟩))
    · exact Or.inr (bounded_aeval _ hy)
    · exact Or.inr (bounded_critical hp hy (hd hx).2)

theorem rationalize (n : ℕ) (S : Set ℂ) (hs : S.Finite) (hd : S ⊆ bounded (n+1)) :
    ∃ p : Poly, Pass p S (bounded 1) := by
  induction n generalizing S with
  | zero => exact ⟨X,identity hd⟩
  | succ n ih =>
    obtain ⟨p,hp⟩ := lower (Nat.succ_pos n) hs.toFinset.card hs.toFinset le_rfl (by simpa using hd)
    have ht := hp.mono (show S ⊆ (hs.toFinset : Set ℂ) ∪ bounded (n+1) by simp)
    obtain ⟨q,hq⟩ := ih (values p S) (finite_values hp.1 hs) ht.2
    exact ⟨q.comp p,Pass.comp ⟨hp.1,subset_rfl⟩ hq⟩

end
end ZilberPink.Belyi
