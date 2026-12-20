import ZilberPink.SpinDimensionGain
import ZilberPink.MTListSingle

/-! Counting independent positive-rank factors along an ordered list. -/

namespace ZilberPink.Fuchsian.SpinSquare.Dimension

open Coordinates Matrix Module Function Set WeightedVariation HodgeSum
noncomputable section

variable {ι : Type} (F : ι → Frame)

@[simp] theorem size_nil : size F [] = 0 := by
  apply Filtered.rank_eq_zero_of_le
  intro T _
  rw [Subsingleton.elim (α := Mat 0) T 0]
  exact Submodule.zero_mem _

theorem increment_one (A : Frame) (L : List ι) :
    delta A.system (joint F L) = 1 ↔ A.rank = 1 ∧ ∀ i ∈ L, ¬ A.Matches (F i) := by
  induction L with
  | nil =>
    change (sum [A.system]).V.pointOrbitRank Joint.mark - size F [] = 1 ↔ _
    rw [sum_singleton,size_nil,sub_zero]
    simp only [List.not_mem_nil,IsEmpty.forall_iff,implies_true,and_true]
    rfl
  | cons i L ih =>
    change delta A.system ((F i).system.plus (joint F L)) = 1 ↔ _
    rw [delta_one_plus,ih,pair_one]
    simp only [List.forall_mem_cons]
    tauto

theorem increment_bounds (i : ι) (L : List ι) :
    0 ≤ size F (i :: L) - size F L ∧ size F (i :: L) - size F L ≤ 1 := by
  have h := delta_bounds (F i).system (joint F L)
  exact ⟨h.1,h.2.trans (F i).bounds.2⟩

theorem size_le (L : List ι) : size F L ≤ L.length := by
  induction L with
  | nil => simp
  | cons i L ih =>
    have h := increment_bounds F i L
    simp only [List.length_cons]
    omega

theorem size_eq_length (L : List ι) (hn : L.Nodup) :
    size F L = L.length ↔ ∀ i ∈ L, (F i).rank = 1 ∧ ∀ j ∈ L, i ≠ j → ¬(F i).Matches (F j) := by
  induction L with
  | nil => simp
  | cons i L ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    have h := increment_bounds F i L
    have h' := size_le F L
    have he : size F (i :: L) = (i :: L).length ↔
        delta (F i).system (joint F L) = 1 ∧ size F L = L.length := by
      change _ ↔ size F (i :: L) - size F L = 1 ∧ _
      simp only [List.length_cons]
      omega
    rw [he,increment_one,ih hn]
    constructor
    · rintro ⟨⟨ha,hm⟩,hk⟩ j hj
      rcases List.mem_cons.mp hj with rfl | hjL
      · refine ⟨ha,fun k hh hne => ?_⟩
        exact hm k ((List.mem_cons.mp hh).resolve_left hne.symm)
      refine ⟨(hk j hjL).1,fun k hh hne => ?_⟩
      rcases List.mem_cons.mp hh with rfl | hh
      · exact fun hh => hm j hjL hh.symm
      exact (hk j hjL).2 k hh hne
    intro hk
    have ha := hk i (List.mem_cons_self ..)
    refine ⟨⟨ha.1,fun j hj => ha.2 j (List.mem_cons_of_mem _ hj) (fun he => hi (he ▸ hj))⟩,?_⟩
    intro j hj
    have hb := hk j (List.mem_cons_of_mem _ hj)
    exact ⟨hb.1,fun k hh => hb.2 k (List.mem_cons_of_mem _ hh)⟩

theorem compare_size (G : ι → Frame) (hz : ∀ i, (F i).rank = 0 → (G i).rank = 0)
    (hp : ∀ i j, i ≠ j → (F i).rank = 1 → (F j).rank = 1 → (F i).Matches (F j) → (G i).Matches (G j))
    (L : List ι) (hn : L.Nodup) : size G L ≤ size F L := by
  induction L with
  | nil => simp
  | cons i L ih =>
    obtain ⟨hi,hn⟩ := List.nodup_cons.mp hn
    have hk := ih hn
    have h := increment_bounds F i L
    have g := increment_bounds G i L
    by_cases he : size G (i :: L) - size G L = 1
    · obtain ⟨hg,hm⟩ := (increment_one G (G i) L).mp he
      have hf : (F i).rank = 1 := by
        have hb := (F i).bounds
        have hh := hz i
        omega
      have h' : size F (i :: L) - size F L = 1 :=
        (increment_one F (F i) L).mpr ⟨hf,fun j hj hh => hm j hj
          (hp i j (fun he => hi (he ▸ hj)) hf (hh.rank_eq.symm.trans hf) hh)⟩
      omega
    omega

end
end ZilberPink.Fuchsian.SpinSquare.Dimension
