import ZilberPink.ArithmeticRetractHorizontal
import ZilberPink.DiskFlowConst
import ZilberPink.YPBasis

/-!
# Countably many comparisons suffice for a family of horizontal retracts
-/

namespace ZilberPink.Fuchsian.Retract

open Matrix Filter Coordinates Set DiskFlow
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r s : ℕ} {P : Finset ℂ} {A B H : ℂ → Mat r}

theorem det_ne (h : Horizontal P A B H) (ha : ∀ t ∉ P, AnalyticAt ℂ A t)
    (hb : ∀ t ∉ P, AnalyticAt ℂ B t) {z : ℂ} (hz : z ∉ P) (hd : (H z).det ≠ 0) :
    ∀ t ∉ P, (H t).det ≠ 0 := by
  letI := PathCover.pathConnected_punctured P
  let D := PathCover.punctured P
  let T := fun x : D => (H x.val).det ≠ 0
  have hc : IsLocallyConstant T := by
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun x => ?_
    obtain ⟨U,hU,hu⟩ := exists_fundamental (ha _ x.property)
    obtain ⟨V,hV,hv⟩ := exists_fundamental (hb _ x.property)
    have he := connected_germ hu hv ((P.finite_toSet.isClosed.isOpen_compl.eventually_mem x.property).mono h)
    have ht : ∀ᶠ t in 𝓝 x.val, ((H t).det ≠ 0) = T x := by
      filter_upwards [he,hu,hv] with t he hu hv
      rw [he,connect,hU,hV,inv_one,one_mul,mul_one,det_mul,det_mul]
      have hk := (isUnit_nonsing_inv_det _ (isUnit_iff_ne_zero.mpr hu.1)).ne_zero
      simp only [T,ne_eq,mul_eq_zero,hv.1,hk,false_or,or_false]
    exact continuous_subtype_val.continuousAt.eventually ht
  intro t ht
  exact (hc.apply_eq_of_preconnectedSpace ⟨z,hz⟩ ⟨t,ht⟩).mp hd

theorem countable_comparisons {I : Type*} (U : I → Rect r s) (V : I → Rect s r)
    (h : ∀ i, V i * U i = 1) :
    ∃ J : Set I, J.Countable ∧ ∀ i, ∃ j ∈ J, (V i * U j).det ≠ 0 := by
  letI : SecondCountableTopology (Rect s r) := inferInstanceAs (SecondCountableTopology (Fin s → Fin r → ℂ))
  let W := fun i => {x : Rect s r | (x * U i).det ≠ 0}
  have ho (i) : IsOpen (W i) := isOpen_ne_fun ((continuous_id.matrix_mul continuous_const).matrix_det) continuous_const
  have hh : range V ⊆ ⋃ i ∈ (Set.univ : Set I), W i := by
    rintro _ ⟨i,rfl⟩
    exact mem_iUnion₂.mpr ⟨i,mem_univ _,by simp [W,h i]⟩
  obtain ⟨J,_,hc,hJ⟩ := (HereditarilyLindelofSpace.isLindelof (range V)).elim_countable_subcover_image
    (fun i _ => ho i) hh
  refine ⟨J,hc,fun i => ?_⟩
  obtain ⟨j,hj,he⟩ := mem_iUnion₂.mp (hJ (mem_range_self i))
  exact ⟨j,hj,he⟩

end
end ZilberPink.Fuchsian.Retract
