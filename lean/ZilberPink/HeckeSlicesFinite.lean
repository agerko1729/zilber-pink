import ZilberPink.HeckeSlicesBound

/-!
# Special members with at most two constant coordinates
-/

namespace ZilberPink.Legendre.HeckeExcess

open Set Coordinates DisjointCusp TriangleCusp ModelObj Factors AffineLine
noncomputable section
variable {k : ℕ} {Z Y : Subvariety (power k).X}

theorem proper_of_small (hy : (joint k).V.data.a Y = k) (hd : 0 < (joint k).V.data.e Y)
    (S : Set (Fin k)) (hs : S.ncard ≤ 2) : Proper Y (fun Z => frozen Z = S) := by
  by_cases h : project (places S) Y = whole (power (Nat.card S)).X
  · exact proper_of_dominant hy hd S h
  have he := project_full _ (places_injective S) hy
  have hl : (joint (Nat.card S)).V.data.a (project (places S) Y) ≤ 2 := by
    rw [he,Nat.card_coe_set_eq]
    exact_mod_cast hs
  exact Proper.pull (places S) (Proper.of_le_two hl (positive_of_proper he h)) (fun _ _ => trivial)

theorem small_full_bound (hy : (joint k).V.data.a Y = k) (hd : 0 < (joint k).V.data.e Y) :
    Proper Y (fun Z => (frozen Z).ncard ≤ 2) := by
  let I := {S : Set (Fin k) // S.ncard ≤ 2}
  exact Proper.union (fun i : I => proper_of_small hy hd i.val i.property)
    (fun Z hZ => ⟨⟨frozen Z,hZ⟩,rfl⟩)

theorem small_bound (hd : 0 < (joint k).V.data.e Y) :
    Proper Y (fun Z => (frozen Z).ncard ≤ 2) := by
  obtain ⟨l,_,e,ha,hr,h⟩ := HeckeDivisor.independent_projection Y
  have ht : 0 < (joint l).V.data.e ((projection_regular e).imageClosure Y) := by
    rw [Variation.source_defect_sdim,hr,(h Y le_rfl).1,←ha,←Variation.source_defect_sdim]
    exact hd
  exact Proper.pull e (small_full_bound hr ht) (fun _ hZ => (frozen_project_le _ (injective_of_full_projection hr)).trans hZ)

theorem finite_maximal_two_frozen {A : Set (power k).X} (hA : IsClosed A) :
    (maximalMembers {Z ∈ inside A | (frozen Z).ncard ≤ 2 ∧ (joint k).V.data.e Z = 0}).Finite :=
  finite_maximal_of_bound (fun Z => (frozen Z).ncard ≤ 2)
    (fun h hz => (ncard_mono (frozen_anti h)).trans hz) (fun _ hd => small_bound hd) _ hA

theorem finite_special_two_frozen {A : Set (power k).X} (hA : IsClosed A) :
    FiniteUnion {Z ∈ inside A | (frozen Z).ncard ≤ 2 ∧ Z ∈ (joint k).V.data.special} := by
  simp only [special_iff]
  exact (finiteUnion_iff_maximal (power k).smooth.1).mpr (finite_maximal_two_frozen hA)

theorem finite_strict_two_frozen (hd : (joint k).V.data.e Y ≤ 1) :
    FiniteUnion {Z | Z ≤ Y ∧ (frozen Z).ncard ≤ 2 ∧ (joint k).V.data.e Z < (joint k).V.data.e Y} := by
  by_cases he : (joint k).V.data.e Y = 0
  · apply (finiteUnion_iff_maximal (power k).smooth.1).mpr
    refine finite_empty.subset (fun Z hz => ?_)
    exact (nonneg Z).not_gt (hz.1.2.2.trans_eq he)
  have hh : ∀ Z, (joint k).V.data.e Z < (joint k).V.data.e Y ↔ (joint k).V.data.e Z = 0 := by
    intro Z
    have h := nonneg Y
    have h' := nonneg Z
    omega
  simp only [hh]
  exact (finiteUnion_iff_maximal (power k).smooth.1).mpr (finite_maximal_two_frozen Y.isClosed)

theorem frozen_ne_univ (h : 0 < sdim Z) : frozen Z ≠ univ := by
  letI := (power k).M.t1
  intro he
  obtain ⟨z,hz⟩ := Z.isIrreducible.nonempty
  have hs : Z ≤ point z := by
    intro x hx
    apply parameters_injective
    funext i
    obtain ⟨c,hc⟩ := (show i ∈ frozen Z from he.symm ▸ mem_univ i)
    exact (hc hx).trans (hc hz).symm
  have ht := (sdim_strictMono (power k).smooth.1).monotone hs
  rw [(power k).point_dim] at ht
  exact h.not_ge ht

theorem positive_bound (hy : (joint k).V.data.a Y = k) (hd : 0 < (joint k).V.data.e Y)
    (hs : ∀ S : Set (Fin k), S ≠ univ → 3 ≤ S.ncard → project (places S) Y = whole (power (Nat.card S)).X) :
    Proper Y (fun Z => 0 < sdim Z) := by
  let I := {S : Set (Fin k) // S ≠ univ}
  have hb (i : I) : Proper Y (fun Z => frozen Z = i.val) := by
    by_cases h : i.val.ncard ≤ 2
    · exact proper_of_small hy hd i.val h
    exact proper_of_dominant hy hd i.val (hs i.val i.property (by omega))
  exact Proper.union hb (fun Z hZ => ⟨⟨frozen Z,frozen_ne_univ hZ⟩,rfl⟩)

theorem positive_strict_bound (hy : (joint k).V.data.a Y = k) (hd : (joint k).V.data.e Y = 1)
    (hs : ∀ S : Set (Fin k), S ≠ univ → 3 ≤ S.ncard → project (places S) Y = whole (power (Nat.card S)).X) :
    ∃ D : Set (power k).X, IsClosed D ∧ ¬ (Y : Set (power k).X) ⊆ D ∧
      ∀ Z ≤ Y, 0 < sdim Z → (joint k).V.data.e Z < (joint k).V.data.e Y → (Z : Set (power k).X) ⊆ D := by
  obtain ⟨D,hD,hn,h⟩ := positive_bound hy (by omega) hs
  refine ⟨D,hD,hn,fun Z hz hm he => h Z hz hm ?_⟩
  have ht := nonneg Z
  omega

end
end ZilberPink.Legendre.HeckeExcess
