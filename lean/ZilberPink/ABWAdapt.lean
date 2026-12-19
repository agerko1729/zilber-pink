import ZilberPink.ABWEliminate

/-!
# Small integral coordinates adapted to a saturation

Starting from the standard basis, add one input column
at a time. Both the integral basis and its dual stay
within a polynomial bound depending only on the format.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace ShortRows

variable {q n : ℕ}

theorem saturation_saturated {E : Type} [AddCommGroup E] [Module R E] (D : Submodule R E) :
    saturation (saturation D) ≤ saturation D := by
  rintro x ⟨t,ht,s,hs,he⟩
  exact ⟨s*t,mul_ne_zero hs ht,by rwa [mul_smul]⟩

namespace Frame

def adaptBound (q h : ℕ) : ℕ → ℕ
  | 0 => h + (standard q).weight
  | t+1 => pivotBound q (adaptBound q h t) q

theorem le_adaptBound (q h t : ℕ) : h ≤ adaptBound q h t := by
  induction t with
  | zero => exact Nat.le_add_right _ _
  | succ t ih => exact ih.trans (le_pivotBound _ _ _)

private theorem adjoin (F : Frame q) (J : Finset (Fin q)) (M : Submodule R (Space q))
    (hs : saturation M ≤ M) (hj : F.space J ≤ M) {h : ℕ} (hF : F.weight ≤ h)
    (v : ZVec q) (hm : column v ∈ M) (hv : height v ≤ h) :
    ∃ (G : Frame q) (K : Finset (Fin q)), G.weight ≤ pivotBound q h q ∧
      G.space K ≤ M ∧ F.space J ≤ G.space K ∧ column v ∈ G.space K := by
  by_cases hx : column v ∈ F.space J
  · exact ⟨F,J,hF.trans (le_pivotBound _ _ _),hj,le_rfl,hx⟩
  rw [mem_space] at hx
  push Not at hx
  obtain ⟨p,hp,he⟩ := hx
  rw [eval,test_column,Int.cast_ne_zero] at he
  obtain ⟨G,hg,heq,hn,hz⟩ := F.isolate v hF hv p he J hp
  have h' := G.space_eq heq
  have hi : G.space J ≤ M := h' ▸ hj
  have hw : column v ∈ G.space (insert p J) := by
    refine G.mem_space.mpr fun i hi => ?_
    rw [eval,test_column,hz i hi,Int.cast_zero]
  have hm' : column (G.vec p) ∈ M := by
    let c := G.eval p (column v)
    have hc : c ≠ 0 := by
      unfold c
      rw [eval,test_column,Int.cast_ne_zero]
      exact hn
    have ha : column v - c • column (G.vec p) ∈ G.space J := by
      refine G.mem_space.mpr fun i hi => ?_
      rw [map_sub,map_smul,eval_vec,smul_eq_mul]
      by_cases hh : i = p
      · rw [hh,if_pos rfl,mul_one,sub_self]
      rw [if_neg hh,mul_zero,sub_zero]
      exact G.mem_space.mp hw i (by simpa only [Finset.mem_insert,not_or] using And.intro hh hi)
    refine hs ⟨c,hc,?_⟩
    have hb := M.sub_mem hm (hi ha)
    rwa [sub_sub_cancel] at hb
  refine ⟨G,insert p J,hg,?_,?_,hw⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,hj',rfl⟩
    rcases Finset.mem_insert.mp hj' with rfl | hh
    · exact hm'
    exact hi (G.vec_mem hh)
  rw [← h']
  exact Submodule.span_mono (Set.image_mono (Finset.subset_insert _ _))

theorem adapted (B : Fin n → ZVec q) :
    ∃ (F : Frame q) (J : Finset (Fin q)), F.weight ≤ adaptBound q (size B) n ∧
      F.space J = saturation (columns B) := by
  let M := saturation (columns B)
  have H (t : ℕ) (ht : t ≤ n) : ∃ (F : Frame q) (J : Finset (Fin q)), F.weight ≤ adaptBound q (size B) t ∧
      F.space J ≤ M ∧ ∀ i, i.val < t → column (B i) ∈ F.space J := by
    induction t with
    | zero =>
      refine ⟨standard q,∅,Nat.le_add_left _ _,?_,fun _ he => (Nat.not_lt_zero _ he).elim⟩
      simp [space]
    | succ t ih =>
      obtain ⟨F,J,hF,hj,hc⟩ := ih (by omega)
      let j : Fin n := ⟨t,by omega⟩
      obtain ⟨G,K,hg,hk,hc',hw⟩ := F.adjoin J M (saturation_saturated _) hj hF
        (B j) (le_saturation _ (column_mem _ _)) ((height_le_size _ _).trans (le_adaptBound _ _ _))
      refine ⟨G,K,hg,hk,fun i hi => ?_⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hh | hh
      · exact hc' (hc i hh)
      rwa [show i = j from Fin.ext hh]
  obtain ⟨F,J,hF,hj,hc⟩ := H n le_rfl
  refine ⟨F,J,hF,le_antisymm hj (saturation_le _ ?_ (F.saturated J))⟩
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact hc i i.isLt

end Frame

end ShortRows

end
end ZilberPink.DyadicOrbit
