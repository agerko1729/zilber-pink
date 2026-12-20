import ZilberPink.HeckeExcessBound
import ZilberPink.FiniteUnion

/-!
# Strongly special members in arbitrary powers of the Legendre line
-/

namespace ZilberPink.Legendre.HeckeExcess

open Set Coordinates DisjointCusp TriangleCusp TopologicalSpace
noncomputable section
variable {k : ℕ}

theorem finite_maximal_of_bound (P : Subvariety (power k).X → Prop)
    (hP : ∀ {Y Z}, Z ≤ Y → P Z → P Y)
    (h : ∀ Y, 0 < (joint k).V.data.e Y →
      ∃ D : Set (power k).X, IsClosed D ∧ ¬ (Y : Set (power k).X) ⊆ D ∧
        ∀ Z ≤ Y, P Z → (joint k).V.data.e Z = 0 → (Z : Set (power k).X) ⊆ D)
    (A : Set (power k).X) (hA : IsClosed A) :
    (maximalMembers {Z ∈ inside A | P Z ∧ (joint k).V.data.e Z = 0}).Finite := by
  letI := (power k).M.noetherian
  letI : WellFoundedLT (Subvariety (power k).X) :=
    StrictMono.wellFoundedLT (f:=fun Y : Subvariety (power k).X => (⟨Y,Y.isClosed⟩ : Closeds (power k).X))
      (fun _ _ h => h)
  let H (D : Set (power k).X) := maximalMembers {Z ∈ inside D | P Z ∧ (joint k).V.data.e Z = 0}
  have hr {D E} (h : D ⊆ E) {Z} (hZ : Z ∈ H E) (hz : Z ∈ inside D) : Z ∈ H D :=
    ⟨⟨hz,hZ.1.2⟩,fun W hw => hZ.2 W ⟨hw.1.trans h,hw.2⟩⟩
  have hy (Y : Subvariety (power k).X) : (H Y).Finite := by
    induction Y using (wellFounded_lt (α:=Subvariety (power k).X)).induction with
    | h Y ih =>
      rcases (nonneg Y).eq_or_lt with he | he
      · refine (finite_singleton Y).subset (fun Z hz => ?_)
        have hm : Z ≤ Y := hz.1.1
        by_contra hn
        exact hz.2 Y ⟨Subset.rfl,hP hm hz.1.2.1,he.symm⟩ (lt_of_le_of_ne hm hn)
      obtain ⟨D,hD,hn,ht⟩ := h Y he
      let T := maximalMembers (inside ((Y : Set (power k).X) ∩ D))
      have hf : T.Finite := finite_maximalMembers_inside (Y.isClosed.inter hD)
      have hlt (W) (hw : W ∈ T) : W < Y := lt_of_le_of_ne (hw.1.trans inter_subset_left)
        (fun e => hn (e ▸ hw.1.trans inter_subset_right))
      refine (hf.biUnion (fun W hw => ih W (hlt W hw))).subset ?_
      intro Z hz
      obtain ⟨W,hW,hw⟩ := exists_maximal_inside (Y.isClosed.inter hD)
        (Z:=Z) (subset_inter hz.1.1 (ht _ hz.1.1 hz.1.2.1 hz.1.2.2))
      exact mem_iUnion₂.mpr ⟨W,hW,hr (hlt _ hW).le hz hw⟩
  refine ((finite_maximalMembers_inside hA).biUnion (fun Y _ => hy Y)).subset ?_
  intro Z hz
  obtain ⟨Y,hY,he⟩ := exists_maximal_inside hA hz.1.1
  exact mem_iUnion₂.mpr ⟨Y,hY,hr hY.1 hz he⟩

theorem Varying.mono {Y Z : Subvariety (power k).X} (hz : Varying Z) (h : Z ≤ Y) : Varying Y :=
  fun i c he => hz i c (Subset.trans h he)

theorem finite_maximal_varying {A : Set (power k).X} (hA : IsClosed A) :
    (maximalMembers {Z ∈ inside A | Varying Z ∧ (joint k).V.data.e Z = 0}).Finite := by
  apply finite_maximal_of_bound Varying (fun h hz => hz.mono h) _ _ hA
  intro Y hd
  obtain ⟨D,hD,hn,h⟩ := general_bound hd
  exact ⟨D,hD,hn,fun Z hz he hd => h Z ⟨hz,he,hd⟩⟩

theorem finite_strongly_special {A : Set (power k).X} (hA : IsClosed A) :
    FiniteUnion {Z ∈ inside A | Varying Z ∧ Z ∈ (joint k).V.data.special} := by
  simp only [special_iff]
  exact (finiteUnion_iff_maximal (power k).smooth.1).mpr (finite_maximal_varying hA)

theorem finite_optimal_varying {A : Set (power k).X} (hA : IsClosed A) :
    {Z ∈ optima (joint k).V.data.e (inside A) | Varying Z ∧ (joint k).V.data.e Z = 0}.Finite := by
  refine (finite_maximal_varying hA).subset ?_
  rintro Z ⟨hZ,hv,he⟩
  refine ⟨⟨hZ.1,hv,he⟩,fun W hW hl => ?_⟩
  exact (hZ.2 W hW.1 hl).ne (he.trans hW.2.2.symm)

theorem finite_strict_varying {Y : Subvariety (power k).X} (hd : (joint k).V.data.e Y ≤ 1) :
    FiniteUnion {Z | Z ≤ Y ∧ Varying Z ∧ (joint k).V.data.e Z < (joint k).V.data.e Y} := by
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
  exact (finiteUnion_iff_maximal (power k).smooth.1).mpr (finite_maximal_varying Y.isClosed)

end
end ZilberPink.Legendre.HeckeExcess
