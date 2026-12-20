import ZilberPink.BKUAnchorTuple
import Mathlib.Data.List.Sublists

/-!
# Choosing distinct optimal points with increasing excess on every sublist
-/

namespace ZilberPink.Coordinates.RelativeExcess

open Function Set Filter
open scoped Topology
noncomputable section

open ProjectiveModel OwnEnvelope

open ModelObj WeightedVariation
variable {B : ModelObj} {w : ℤ} (hb : B.M.StableOverAlgebraics) (W : WeightedVariation B.M w)

def points : Set B.X := {x | ZilberPink.point x ∈ optima W.V.data.e univ}

/-- Read the list from tail to head. Every additional member
strictly increases the own excess for every sublist built so far. -/
def Increases : List B.X → Prop
  | [] => True
  | x :: l => Increases l ∧ ∀ k, List.Sublist k l → value hb W k < value hb W (x :: k)

theorem increases_sublist {k l : List B.X} (h : List.Sublist k l) (hl : Increases hb W l) : Increases hb W k := by
  induction h with
  | slnil => exact hl
  | cons _ _ ih => exact ih hl.1
  | cons_cons _ ht ih => exact ⟨ih hl.1,fun l h' => hl.2 l (h'.trans ht)⟩

theorem length_le_value {l : List B.X} (h : Increases hb W l) : (l.length : ℤ) ≤ value hb W l := by
  induction l with
  | nil => rw [value_nil]; exact le_rfl
  | cons x l ih =>
    have h' := ih h.1
    have ht := h.2 l (List.Sublist.refl l)
    rw [List.length_cons]
    omega

theorem exists_next (h : RationalSweep.ArithmeticTest) (hn : (points W).Infinite) (l : List B.X) :
    ∃ x ∈ points W, x ∉ l ∧ ∀ k, List.Sublist k l → value hb W k < value hb W (x :: k) := by
  classical
  let D (k : List B.X) := {x ∈ points W | value hb W (x :: k) ≤ value hb W k}
  let S := (l.toFinset : Set B.X) ∪ ⋃ k ∈ (l.sublists.toFinset : Set (List B.X)), D k
  have hs : S.Finite := l.toFinset.finite_toSet.union
    (l.sublists.toFinset.finite_toSet.biUnion fun k _ => finite_no_increase hb W k h)
  obtain ⟨x,hx,he⟩ := not_subset.mp (show ¬ points W ⊆ S from fun ht => hn (hs.subset ht))
  refine ⟨x,hx,fun ht => he (.inl (List.mem_toFinset.mpr ht)),fun k hk => ?_⟩
  by_contra! ht
  exact he (.inr (mem_iUnion₂.mpr ⟨k,List.mem_toFinset.mpr (List.mem_sublists.mpr hk),hx,ht⟩))

/-- If the arithmetic test holds, infinitely many optimal points
would give arbitrarily long lists with at least unit growth of
joint excess at every step of every ordered sublist. -/
theorem exists_list (h : RationalSweep.ArithmeticTest) (hn : (points W).Infinite) (n : ℕ) :
    ∃ l : List B.X, l.length = n ∧ l.Nodup ∧ (∀ x ∈ l, x ∈ points W) ∧ Increases hb W l := by
  induction n with
  | zero => exact ⟨[],rfl,by simp,by simp,trivial⟩
  | succ n ih =>
    obtain ⟨l,hl,hd,hm,hi⟩ := ih
    obtain ⟨x,hx,he,hh⟩ := exists_next hb W h hn l
    exact ⟨x :: l,by rw [List.length_cons,hl],List.nodup_cons.mpr ⟨he,hd⟩,
      by simpa only [List.forall_mem_cons] using And.intro hx hm,hi,hh⟩

end
end ZilberPink.Coordinates.RelativeExcess
