import ZilberPink.Order
import Mathlib.Data.Set.Lattice

/-!
# From two optimality problems to atypicality (§9)

The order is inclusion of irreducible subvarieties. The label `g` need
only test equality of generic groups on *nested* subvarieties. For example
one can use dimensions of connected groups in compatible markings.
The lemmas below are general implications for such data. The local
dimension estimates of Lemma 9.2 are hypotheses.
-/

namespace ZilberPink
open Set

variable {α : Type*} [PartialOrder α] {β : Type*}

/-- Numerical data for both defects. All subtractions are signed. -/
structure Data (α β : Type*) where
  /-- Whole base. -/
  base : α
  /-- Source dimension. -/
  dim : α → ℤ
  /-- Dimension of the full Mumford–Tate domain. -/
  a : α → ℤ
  /-- Period dimension. -/
  p : α → ℤ
  /-- Generic group label. -/
  g : α → β

namespace Data

variable (D : Data α β)

/-- Source defect. It can be negative. -/
def e (x : α) : ℤ := D.a x - D.dim x

/-- Period defect. -/
def δ (x : α) : ℤ := D.a x - D.p x

/-- Specialness is always tested on the whole base. -/
def special : Set α := {x | ∀ y, x < y → D.g y ≠ D.g x}

/-- Strict numerical atypicality, with no restriction on period dimension. -/
def numerical : Set α := {x | x ∈ D.special ∧ D.δ x < D.δ D.base}

/-- The parameter `A` lists subvarieties contained in the preimage of the
singular period image. It need not have an irreducible largest member. -/
def atypical (A : Set α) : Set α := D.numerical ∪ (D.special ∩ A)

/-- The two inequalities from Lemma 9.2 are only required with a
*special* lower endpoint. No generic finiteness of the period map is assumed. -/
structure Bounds : Prop where
  dim_le : ∀ x, D.dim x ≤ D.dim D.base
  dim_lt : StrictMono D.dim
  period_mono : Monotone D.p
  domain_eq : ∀ {x y}, x ≤ y → D.g x = D.g y → D.a x = D.a y
  fiber_le : ∀ {x y}, x ∈ D.special → x ≤ y → D.dim y - D.p y ≤ D.dim x - D.p x
  codim_le : ∀ {x y}, x ∈ D.special → x ≤ y → D.dim y - D.dim x ≤ D.a y - D.a x

variable {D}

/-- Special enlargement without choosing a unique special closure. -/
theorem exists_special (h : D.Bounds) (x : α) :
    ∃ y ∈ D.special, x ≤ y ∧ D.g y = D.g x := by
  obtain ⟨y, ⟨hy, hm⟩, hxy⟩ :=
    exists_maximal_above D.dim {y | D.g y = D.g x} (D.dim D.base)
      (fun y _ => h.dim_le y) (fun _ _ _ _ hlt => h.dim_lt hlt) (x := x) rfl
  refine ⟨y, ?_, hxy, hy⟩
  intro z hyz hg
  exact hm z (hg.trans hy) hyz

theorem numerical_maximal_optimal (h : D.Bounds) :
    maximalMembers D.numerical ⊆ optima D.e Set.univ := by
  rintro x ⟨⟨hx, hδx⟩, hm⟩
  refine ⟨Set.mem_univ _, ?_⟩
  intro y _ hxy
  obtain ⟨c, hc, hyc, hg⟩ := exists_special h y
  have hδc : D.δ D.base ≤ D.δ c :=
    le_of_not_gt (fun hh => hm c ⟨hc, hh⟩ (lt_of_lt_of_le hxy hyc))
  have ha := h.domain_eq hyc hg.symm
  have hp := h.period_mono hyc
  have hf := h.fiber_le hx hxy.le
  unfold e
  unfold δ at hδx hδc
  omega

/-- Maximal special subvarieties inside a proper input are optimal there.
The special enlargement of a competitor is allowed to leave the input. -/
theorem inside_maximal_optimal (h : D.Bounds) (A : Set α) :
    maximalMembers (D.special ∩ A) ⊆ optima D.e A := by
  rintro x ⟨⟨hx, hxA⟩, hm⟩
  refine ⟨hxA, ?_⟩
  intro y hy hxy
  obtain ⟨c, hc, hyc, hg⟩ := exists_special h y
  have hne : y ≠ c := by
    intro heq
    subst c
    exact hm y ⟨hc, hy⟩ hxy
  have hd := h.dim_lt (lt_of_le_of_ne hyc hne)
  have ha := h.domain_eq hyc hg.symm
  have hcod := h.codim_le hx (hxy.le.trans hyc)
  unfold e
  omega

/-- The two classes of exceptions can overlap. -/
theorem atypical_maximal_optimal (h : D.Bounds) (A : Set α) :
    maximalMembers (D.atypical A) ⊆ optima D.e Set.univ ∪ optima D.e A := by
  intro x hx
  rcases maximalMembers_union_subset D.numerical (D.special ∩ A) hx with hn | hs
  · exact Or.inl (numerical_maximal_optimal h hn)
  · exact Or.inr (inside_maximal_optimal h A hs)

/-- The numerical and combined assertions of §9.3, conditional on the
two optimality problems and the geometric inequalities. -/
theorem finite_maxima (h : D.Bounds) (A : Set α)
    (hS : (optima D.e Set.univ).Finite) (hA : (optima D.e A).Finite) :
    (maximalMembers D.numerical).Finite ∧ (maximalMembers (D.atypical A)).Finite :=
  ⟨hS.subset (numerical_maximal_optimal h),
    (hS.union hA).subset (atypical_maximal_optimal h A)⟩

/-- The whole union, including period dimension zero, is covered by maximal
members. This argument alone asserts no finiteness. -/
theorem locus_eq_union_maxima {X : Type*} (h : D.Bounds) (U : Set α)
    (points : α → Set X) (mono : Monotone points) :
    (⋃ x ∈ U, points x) = ⋃ y ∈ maximalMembers U, points y := by
  ext t
  simp only [Set.mem_iUnion]
  constructor
  · rintro ⟨x, hx, ht⟩
    obtain ⟨y, hy, hxy⟩ := exists_maximal_above D.dim U (D.dim D.base)
      (fun x _ => h.dim_le x) (fun _ _ _ _ hlt => h.dim_lt hlt) hx
    exact ⟨y, hy, mono hxy ht⟩
  · rintro ⟨y, hy, ht⟩
    exact ⟨y, hy.1, ht⟩

end Data
end ZilberPink
