import ZilberPink.AATComparison
import ZilberPink.CompactBasisCriterion

/-!
# Uniform marked heights on a compact base

The choice of a marking among finitely many is local on the base.
It is independent of the subvarieties and works at all nearby
points of maximal group dimension for each of them.
-/

namespace ZilberPink.Coordinates.Variation

open Set Tensor
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r)

theorem compact_marked_heights (hs : M.Smooth) (hk : M.ClassicallyCompact) :
    ∃ (S : Finset X) (C : ℕ), ∀ x, ∃ i ∈ S, M.Near x (fun y => y ∈ V.patch i ∧
      ∀ (Z : Subvariety X), y ∈ (Z : Set X) → V.dimPointLie y = V.data.g Z →
        let b := pointBasisHeight V.weight V.label (V.H i y)
        b ≤ C * V.intrinsicHeight Z ∧ V.intrinsicHeight Z ≤ C * b) := by
  classical
  choose c hc using fun i => V.near_marked_heights hs (V.covers i)
  let P := fun i y => y ∈ V.patch i ∧ ∀ (Z : Subvariety X), y ∈ (Z : Set X) →
    V.dimPointLie y = V.data.g Z →
    let b := pointBasisHeight V.weight V.label (V.H i y)
    b ≤ c i * V.intrinsicHeight Z ∧ V.intrinsicHeight Z ≤ c i * b
  have h (i) : M.Near i (P i) := ((V.openPatch i i (V.covers i)).and (hc i)).mono
    (fun _ h => ⟨h.1,fun Z hy hm => h.2 Z hy h.1 hm⟩)
  obtain ⟨S,hS⟩ := hk (fun i => {x | M.Near x (P i)}) (fun i => (h i).near)
  refine ⟨S,S.sup c,fun x => ?_⟩
  obtain ⟨i,hi,hx⟩ := hS x
  change M.Near x (P i) at hx
  refine ⟨i,hi,hx.mono fun _ h => ⟨h.1,fun Z hy hm => ?_⟩⟩
  have hh := h.2 Z hy hm
  have hle : c i ≤ S.sup c := Finset.le_sup hi
  exact ⟨hh.1.trans (Nat.mul_le_mul_right _ hle),hh.2.trans (Nat.mul_le_mul_right _ hle)⟩

theorem finite_special_intrinsicHeight (hs : M.Smooth) (hk : M.ClassicallyCompact) (H : ℕ) :
    {Z ∈ V.data.special | V.intrinsicHeight Z ≤ H}.Finite := by
  classical
  obtain ⟨S,C,hC⟩ := V.compact_marked_heights hs hk
  have hf : (⋃ i ∈ (S : Set X), V.data.special ∩ V.basesBelow i (C*H)).Finite :=
    S.finite_toSet.biUnion fun i _ =>
      V.finite_special_basesBelow hs (V.closedTransported_of_projective hs.2 hk.projective) i _
  apply hf.subset
  rintro Z ⟨hZ,hH⟩
  obtain ⟨x,hx,hm⟩ := (V.group_isGreatest Z).1
  obtain ⟨i,hi,h⟩ := hC x
  obtain ⟨hp,hb⟩ := h.self
  refine mem_iUnion₂.mpr ⟨i,hi,hZ,x,hx,hm,i,hp,V.transition hp hp,
    V.transition_integral hp hp,V.isometry i i x hp hp,?_⟩
  have he : (V.transition hp hp).l = 1 := by simp [transition,V.id_change i x hp]
  rw [he,one_mul]
  exact (hb Z hx hm).1.trans (Nat.mul_le_mul_left _ hH)

theorem finite_iff_bounded_intrinsicHeight (hs : M.Smooth) (hk : M.ClassicallyCompact)
    {U : Set (Subvariety X)} (hu : U ⊆ V.data.special) :
    U.Finite ↔ ∃ H : ℕ, ∀ Z ∈ U, V.intrinsicHeight Z ≤ H := by
  constructor
  · intro h
    obtain ⟨H,hH⟩ := (h.image V.intrinsicHeight).bddAbove
    exact ⟨H,fun _ h => hH (mem_image_of_mem _ h)⟩
  rintro ⟨H,hH⟩
  exact (V.finite_special_intrinsicHeight hs hk H).subset fun _ h => ⟨hu h,hH _ h⟩

end
end ZilberPink.Coordinates.Variation
