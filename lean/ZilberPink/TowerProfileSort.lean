import ZilberPink.TowerGrowthLines
import Mathlib.Data.Fintype.List

/-! # Covering the entire strip by finitely many ordered profiles -/

namespace ZilberPink.Coordinates.JointCusp.Tower

variable {k : ℕ}

/-- A finite set of possible orders for the groups of equal heights. -/
abbrev Order (k : ℕ) := {T : {L : List (Index k) // L.Nodup} // T.val.Pairwise (· ⊆ ·)}

noncomputable def high (a : Fin k → ℝ) (c : ℝ) : Index k := Finset.univ.filter fun i => c ≤ a i

@[simp] theorem mem_high (a : Fin k → ℝ) (c : ℝ) (i : Fin k) : i ∈ high a c ↔ c ≤ a i := by
  simp [high]

theorem high_anti (a : Fin k → ℝ) : Antitone (high a) := by
  intro c t ht i hi
  simpa only [mem_high] using ht.trans ((mem_high a _ _).mp hi)

noncomputable def minimum (a : Fin k → ℝ) (I : Index k) : ℝ :=
  if h : I.Nonempty then I.inf' h a else 0

theorem minimum_high (a : Fin k → ℝ) (c : ℝ) (hc : c ∈ Set.range a) : minimum a (high a c) = c := by
  obtain ⟨i,rfl⟩ := hc
  have hi : i ∈ high a (a i) := (mem_high ..).mpr le_rfl
  rw [minimum,dif_pos ⟨i,hi⟩]
  exact le_antisymm (Finset.inf'_le a hi) (Finset.le_inf' _ _ fun j hj => (mem_high ..).mp hj)

theorem minimum_total (a : Fin k → ℝ) (i : Fin k) : minimum a Finset.univ ≤ a i := by
  rw [minimum,dif_pos ⟨i,Finset.mem_univ _⟩]
  exact Finset.inf'_le _ (Finset.mem_univ _)

theorem sorted_profile (a : Fin k → ℝ) (L : List ℝ) (hs : L.Pairwise (· ≥ ·)) (hn : L.Nodup)
    (hm : ∀ c ∈ L, c ∈ Set.range a) :
    let T := L.map (high a)
    T.Nodup ∧ T.Pairwise (· ⊆ ·) ∧ admissible (minimum a) (minimum a Finset.univ) T ∧
      ∀ i, a i ∈ L → height (minimum a) T i = a i := by
  induction L with
  | nil => simp [admissible]
  | cons c L ih =>
    obtain ⟨hl,hs⟩ := List.pairwise_cons.mp hs
    obtain ⟨hu,hn⟩ := List.nodup_cons.mp hn
    have hm' : ∀ t ∈ L, t ∈ Set.range a := fun t ht => hm t (List.mem_cons_of_mem _ ht)
    have hc := hm c (List.mem_cons_self ..)
    obtain ⟨hn,hs,hy,hg⟩ := ih hs hn hm'
    refine ⟨List.nodup_cons.mpr ⟨?_,hn⟩,List.pairwise_cons.mpr ⟨?_,hs⟩,⟨?_,hy⟩,fun i hi => ?_⟩
    · rintro he
      obtain ⟨t,ht,he⟩ := List.mem_map.mp he
      have hh := congrArg (minimum a) he
      rw [minimum_high _ _ hc,minimum_high _ _ (hm' _ ht)] at hh
      exact hu (hh ▸ ht)
    · intro I hI
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hI
      exact high_anti a (hl t ht)
    · change minimum a (first (L.map _)) ≤ minimum a (high a c)
      rw [minimum_high _ _ hc]
      cases L with
      | nil => obtain ⟨j,rfl⟩ := hc;exact minimum_total _ _
      | cons t L =>
        change minimum a (high a t) ≤ c
        rw [minimum_high _ _ (hm' _ (List.mem_cons_self ..))]
        exact hl _ (List.mem_cons_self ..)
    rw [List.map_cons,height]
    by_cases he : a i = c
    · simp [he,minimum_high a c hc]
    have hi' : a i ∈ L := (List.mem_cons.mp hi).resolve_left he
    have ht : i ∉ high a c := fun hx => he (le_antisymm (hl _ hi') ((mem_high ..).mp hx))
    rw [if_neg ht,hg i hi']

theorem exists_order (a : Fin k → ℝ) :
    ∃ T : Order k, admissible (minimum a) (minimum a Finset.univ) T.val.val ∧
      height (minimum a) T.val.val = a := by
  classical
  let F := Finset.univ.image a
  let L := F.sort (· ≥ ·)
  have he (c) : c ∈ L ↔ c ∈ Set.range a := by simp [L,F]
  obtain ⟨hn,ht,hy,hg⟩ := sorted_profile a L (Finset.pairwise_sort ..) (Finset.sort_nodup ..) fun c => (he c).mp
  exact ⟨⟨⟨_,hn⟩,ht⟩,hy,funext fun i => hg i ((he _).mpr (Set.mem_range_self _))⟩

end ZilberPink.Coordinates.JointCusp.Tower
