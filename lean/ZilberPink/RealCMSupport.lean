import ZilberPink.RealCMTwoValues

/-!
# Finiteness of optimal loci if all but finitely many CM tuples have at most two distinct values
-/

namespace ZilberPink.Legendre.RealCM

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates Factors ModelObj TriangleCusp AffineLine
variable {k : ℕ} {Y : Subvariety (power k).X}

theorem finite_of_small_support {R : Set (power k).X} (hR : IsClosed R)
    (hr : ∀ x ∈ R, (joint k).V.pointOrbitRank x ≤ 2) (hd : (joint k).V.data.e Y ≤ 1)
    (hc : {x ∈ (Y : Set (power k).X) | (joint k).V.pointOrbitRank x = 0 ∧ x ∉ R}.Finite) :
    (optima (joint k).V.data.e (inside (Y : Set (power k).X))).Finite := by
  let S := power k
  let V := (joint k).V
  let P := standardParameters.power origin line k
  let f := external_regular origin line k regular_axis_gain
  letI := S.M.t1
  let C := {x ∈ (Y : Set S.X) | V.pointOrbitRank x = 0 ∧ x ∉ R}
  let H := (Y : Set S.X) ∩ (R ∪ C)
  have hH : IsClosed H := Y.isClosed.inter (hR.union hc.isClosed)
  have ht : (optima V.data.e (inside H)).Finite := by
    apply P.finite_optima_of_components_le_two f hH
    intro Z hZ
    obtain ⟨x,hx,he⟩ := (V.domain_isGreatest Z).1
    change V.data.a Z ≤ 2
    rw [←he]
    rcases (hZ.1 hx).2 with h | h
    · exact hr x h
    rw [h.2.1]
    norm_num
  refine (ht.insert Y).subset fun Z hz => ?_
  by_cases hn : Z = Y
  · exact Or.inl hn
  right
  refine ⟨?_,fun T hT => hz.2 T (hT.trans inter_subset_left)⟩
  let g := fun _ : S.X => Classical.arbitrary origin.X
  have hg : S.M.RegularInCharts origin.M g := S.M.regular_const _ _
  have hu : Injective (fun x => (g x,values (externalMap origin line axis k) x)) :=
    fun _ _ h => values_ordinary_injective k (Prod.mk.inj h).2
  have he := (hz.2 Y Subset.rfl (lt_of_le_of_ne (show Z ≤ Y from hz.1) hn)).trans_le hd
  have hl := P.dimension_le hg f hu Z
  have he' : sdim Z = sdim (whole origin.X) + V.data.a Z := by
    rw [Variation.source_defect_sdim] at he
    change V.data.a Z - sdim Z < 1 at he
    change sdim Z ≤ sdim (whole origin.X) + V.data.a Z at hl
    rw [origin_dimension] at hl ⊢
    omega
  change (Z : Set S.X) ⊆ H
  rw [← P.dense_CM_of_dimension hg f hu he']
  refine closure_minimal ?_ hH
  intro x hx
  by_cases h : x ∈ R
  · exact ⟨hz.1 hx.1,Or.inl h⟩
  exact ⟨hz.1 hx.1,Or.inr ⟨hz.1 hx.1,(P.point_zero_iff x).mpr hx.2,h⟩⟩

theorem finite_of_two_support {A : Set (Vec k)} (hd : (joint k).V.data.e Y ≤ 1)
    (hi : ∀ x ∈ (Y : Set (power k).X), js (origin.slot line k) x ∈ A)
    (hf : (simultaneous {v ∈ A | ¬TwoValues v}).Finite) :
    (optima (joint k).V.data.e (inside (Y : Set (power k).X))).Finite := by
  let S := power k
  let V := (joint k).V
  let P := standardParameters.power origin line k
  let C := {x ∈ (Y : Set S.X) | V.pointOrbitRank x = 0 ∧ x ∉ twoLocus k}
  have hc : C.Finite := by
    have he : Injective (values (origin.slot line k)) := by
      intro x y h
      exact origin.power_ext line (Subsingleton.elim ..) (fun i => coord_injective (congrFun h i))
    refine (hf.preimage he.injOn).subset fun x hx => ?_
    exact ⟨fun i => (P.point_zero_iff x).mp hx.2.1 (i,0),hi _ hx.1,hx.2.2⟩
  exact finite_of_small_support twoLocus_closed (fun _ hx => twoLocus_rank hx) hd hc
end
end ZilberPink.Legendre.RealCM
