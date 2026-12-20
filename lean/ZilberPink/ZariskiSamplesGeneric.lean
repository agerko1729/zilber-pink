import ZilberPink.ZariskiSamplesRestrictions
import ZilberPink.Cover

/-!
# Making successive Zariski dense choices in general position
-/

namespace ZilberPink.Coordinates.ZariskiSamples

open Set Filter Function

variable {B : ModelObj} {Y : Subvariety B.X}

def initial (a : ℕ → B.X) : ℕ → List B.X
  | 0 => []
  | n + 1 => a n :: initial a n

theorem initial_mem (a : ℕ → B.X) {k n : ℕ} (h : k < n) : a k ∈ initial a n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp h) with ht | rfl
    · exact List.mem_cons_of_mem _ (ih ht)
    exact List.mem_cons_self

/-- All entries lie in the input. Every closed set missing some
point of that input contains only finitely many entries. -/
def Generic (Y : Subvariety B.X) (a : ℕ → B.X) : Prop :=
  (∀ n, a n ∈ (Y : Set B.X)) ∧ ∀ D : Set B.X, IsClosed D → ¬ (Y : Set B.X) ⊆ D → ∀ᶠ n in atTop, a n ∉ D

theorem Generic.dense {a : ℕ → B.X} (h : Generic Y a) : (Y : Set B.X) ⊆ closure (range a) := by
  by_contra hn
  obtain ⟨n,hn⟩ := (h.2 _ isClosed_closure hn).exists
  exact hn (subset_closure (mem_range_self _))

private theorem dense_avoids {T : Set B.X} (ht : (Y : Set B.X) ⊆ closure T)
    {I : Type} [Finite I] (D : I → Set B.X) (hc : ∀ i, IsClosed (D i)) (hn : ∀ i, ¬ (Y : Set B.X) ⊆ D i) :
    ∃ x ∈ T, ∀ i, x ∉ D i := by
  by_contra! hh
  have he : (Y : Set B.X) ⊆ ⋃ i, D i :=
    ht.trans (closure_minimal (fun x hx => mem_iUnion.mpr (hh x hx)) (isClosed_iUnion_of_finite hc))
  obtain ⟨i,hi⟩ := Cover.one_member Y.isIrreducible D hc (fun x hx => mem_iUnion.mp (he hx))
  exact hn i hi

theorem exists_generic {S : Set B.X} (hs : S.Countable) (hy : S ⊆ (Y : Set B.X)) (hY : (Y : Set B.X).Infinite)
    (P : List B.X → B.X → Prop) (hp : ∀ L, (Y : Set B.X) ⊆ closure {x ∈ S | P L x}) :
    ∃ a : ℕ → B.X, Injective a ∧ Generic Y a ∧ ∀ n, a n ∈ S ∧ P (initial a n) (a n) := by
  classical
  let H := {T : Set B.X | ∃ D, IsClosed D ∧ ¬ (Y : Set B.X) ⊆ D ∧ T = S ∩ D}
  have hc : H.Countable := (countable_closed_restrictions B hs).mono (by rintro T ⟨D,hd,_,he⟩;exact ⟨D,hd,he⟩)
  letI := hc.to_subtype
  haveI : Nonempty H := ⟨⟨S ∩ ∅,∅,isClosed_empty,fun h => hY (finite_empty.subset h),rfl⟩⟩
  obtain ⟨g,hg⟩ := exists_surjective_nat H
  choose D hd hn he using fun n => (g n).property
  have hk (n : ℕ) (L : List B.X) : ∃ x ∈ S, P L x ∧ x ∉ L ∧ ∀ i < n, x ∉ D i := by
    let R : Option (Fin n) → Set B.X := fun i => i.elim (L.toFinset : Set B.X) (fun k => D k)
    have hr : ∀ i, IsClosed (R i) := by
      rintro (_|i)
      · exact L.toFinset.finite_toSet.isClosed
      exact hd i
    have hu : ∀ i, ¬ (Y : Set B.X) ⊆ R i := by
      rintro (_|i)
      · exact fun h => hY (L.toFinset.finite_toSet.subset h)
      exact hn i
    obtain ⟨x,hx,ha⟩ := dense_avoids (hp L) R hr hu
    exact ⟨x,hx.1,hx.2,fun h => ha none (List.mem_toFinset.mpr h),fun i hi => ha (some ⟨i,hi⟩)⟩
  choose f hf hp' hL hD using hk
  let u : ℕ → List B.X := Nat.rec [] (fun n L => f n L :: L)
  let a := fun n => f n (u n)
  have eq (n : ℕ) : initial a n = u n := by
    induction n with
    | zero => rfl
    | succ n ih => exact congrArg (List.cons (a n)) ih
  have hne {i j : ℕ} (h : i < j) : a i ≠ a j := by
    intro e
    have ht := initial_mem a h
    rw [eq,e] at ht
    exact hL j (u j) ht
  refine ⟨a,?_,⟨fun n => hy (hf n (u n)),?_⟩,fun n => ⟨hf n (u n),by rw [eq];exact hp' n (u n)⟩⟩
  · intro i j e
    exact le_antisymm (le_of_not_gt fun h => hne h e.symm) (le_of_not_gt fun h => hne h e)
  intro T hT hh
  obtain ⟨i,hi⟩ := hg ⟨S ∩ T,T,hT,hh,rfl⟩
  have ht : S ∩ T = S ∩ D i := (congrArg Subtype.val hi).symm.trans (he i)
  filter_upwards [eventually_gt_atTop i] with n hn' hu
  exact hD n (u n) i hn' (ht.subset ⟨hf n (u n),hu⟩).2

end ZilberPink.Coordinates.ZariskiSamples
