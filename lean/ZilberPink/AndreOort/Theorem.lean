import ZilberPink.AndreOort.Counting
import ZilberPink.HeckeSlicesFinite

/-!
# From isolated CM points to maximal special subvarieties

The induction is on the number of Legendre coordinates. The bound for
dominant projections onto frozen coordinates is uniform in their values.
-/

namespace ZilberPink.Legendre.HeckeExcess

open Set Coordinates DisjointCusp TriangleCusp ModelObj Factors AffineLine
noncomputable section

theorem finite_optimal_cm (k : ℕ) (Y : Subvariety (power k).X) :
    {x : (power k).X | point x ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X)) ∧
      ∀ i, parameters x i ∈ exceptional}.Finite :=
  finite_optimal_cm_of_count Y (cm_count_of_box_count Y (CuspBox.box_count Y))

variable {k : ℕ} {Y : Subvariety (power k).X}

private theorem proper_all (hd : 0 < (joint k).V.data.e Y) : Proper Y (fun _ => True) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hy : (joint k).V.data.a Y = k
    swap
    · obtain ⟨l,hk,e,ha,hr,hp⟩ := HeckeDivisor.independent_projection Y
      have ht : 0 < (joint l).V.data.e (project e Y) := by
        rw [Variation.source_defect_sdim,hr,(hp Y le_rfl).1,←ha,←Variation.source_defect_sdim]
        exact hd
      exact Proper.pull e (ih l (by omega) ht) (fun _ _ => trivial)
    let I := {S : Set (Fin k) // S ≠ univ}
    have hb (S : I) : Proper Y (fun Z => frozen Z = S.val) := by
      by_cases he : project (places S.val) Y = whole (power (Nat.card S.val)).X
      · exact proper_of_dominant hy hd S.val he
      have hm : Nat.card S.val < k := by
        simpa only [Nat.card_coe_set_eq,Nat.card_fin] using ncard_lt_card S.property
      have hf := project_full _ (places_injective S.val) hy
      exact Proper.pull _ (ih _ hm (positive_of_proper hf he)) (fun _ _ => trivial)
    obtain ⟨D,hD,hn,ht⟩ : Proper Y (fun Z => 0 < sdim Z) :=
      Proper.union hb (fun Z hZ => ⟨⟨frozen Z,frozen_ne_univ hZ⟩,rfl⟩)
    let E := {x : (power k).X | point x ∈ optima (joint k).V.data.e (inside (Y : Set (power k).X)) ∧
      ∀ i, parameters x i ∈ exceptional}
    have he : ¬ (Y : Set (power k).X) ⊆ E := by
      obtain ⟨x,hx,hr⟩ := ((joint k).V.domain_isGreatest Y).1
      intro hs
      have hu := ((ordinary_decomposition k).point_zero_iff x).mpr (hs hx).2
      rw [Variation.source_defect_sdim] at hd
      have : 0 ≤ sdim Y := Int.natCast_nonneg _
      omega
    obtain ⟨hc,hp⟩ := bounds_join ⟨hD,hn⟩ ⟨(finite_optimal_cm k Y).isClosed,he⟩
    refine ⟨D ∪ E,hc,hp,fun Z hz _ he x hx => ?_⟩
    by_cases hm : x ∈ D
    · exact .inl hm
    -- Outside D, every larger member through x has positive defect.
    have hl (W : Subvariety (power k).X) (hw : W ≤ Y) (hs : point x < W) :
        0 < (joint k).V.data.e W := by
      have hd' := sdim_strictMono (power k).smooth.1 hs
      rw [(power k).point_dim] at hd'
      exact lt_of_le_of_ne (nonneg W) (fun e => hm (ht _ hw hd' e.symm (hs.le rfl)))
    have hx' : point x ≤ Z := singleton_subset_iff.mpr hx
    have hz' : point x = Z := by
      by_contra hn'
      exact (hl Z hz (lt_of_le_of_ne hx' hn')).ne' he
    rw [←hz'] at he
    exact .inr ⟨⟨hx'.trans hz,fun W hw hs => he.trans_lt (hl W hw hs)⟩,
      ((ordinary_decomposition k).point_zero_iff x).mp (((joint k).V.source_defect_point x).symm.trans he)⟩

theorem andre_oort (Y : Subvariety (power k).X) :
    closure {x ∈ (Y : Set (power k).X) | ∀ i, parameters x i ∈ exceptional} = (Y : Set _) ↔
      Y ∈ (joint k).V.data.special := by
  refine ⟨fun he => ?_,standard_power_dense_CM origin k Y⟩
  apply (special_iff Y).mpr
  by_contra hn
  obtain ⟨D,hD,hp,ht⟩ := proper_all (lt_of_le_of_ne (nonneg Y) (Ne.symm hn))
  apply hp
  rw [←he]
  refine closure_minimal ?_ hD
  rintro x ⟨hx,hm⟩
  refine ht (point x) (singleton_subset_iff.mpr hx) trivial ?_ rfl
  exact ((joint k).V.source_defect_point x).trans (((ordinary_decomposition k).point_zero_iff x).mpr hm)

/-- Finiteness of maximal special members holds on reducible Zariski closed inputs as well. -/
theorem finite_maximal_special {A : Set (power k).X} (hA : IsClosed A) :
    FiniteUnion {Z ∈ inside A | Z ∈ (joint k).V.data.special} := by
  apply (finiteUnion_iff_maximal (power k).smooth.1).mpr
  simpa only [special_iff,true_and] using
    finite_maximal_of_bound (fun _ => True) (fun _ _ => trivial) (fun _ hd => proper_all hd) A hA

theorem finite_optima_defect_one (hd : (joint k).V.data.e Y ≤ 1) :
    (optima (joint k).V.data.e (inside (Y : Set (power k).X))).Finite := by
  refine ((finite_maximal_special Y.isClosed).finite_maximal.insert Y).subset fun Z hz => ?_
  by_cases he : Z = Y
  · exact .inl he
  have hl := (hz.2 Y Subset.rfl (lt_of_le_of_ne (show Z ≤ Y from hz.1) he)).trans_le hd
  have h₀ : (joint k).V.data.e Z = 0 := by have := nonneg Z; omega
  exact .inr ⟨⟨hz.1,(special_iff Z).mpr h₀⟩,
    fun W hw hs => (hz.2 W hw.1 hs).ne (h₀.trans ((special_iff W).mp hw.2).symm)⟩

end
end ZilberPink.Legendre.HeckeExcess
