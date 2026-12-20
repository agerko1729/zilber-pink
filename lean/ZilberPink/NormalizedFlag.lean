import ZilberPink.FlatFormPresentation
import ZilberPink.PlaneComparisonBound
import ZilberPink.PlaneBracketInverse
import ZilberPink.ACXRealization

/-! A unimodular polynomial frame for the filtration in any normalized splitting. -/

namespace ZilberPink.Fuchsian.Infinitesimal.Equations

open Set Filter Coordinates AffineLine PathCover PlaneVariation LogDegree PlaneFlag
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {V : Variation (model P) r}
  {A A' : ℂ → Mat r} {d d' : Fin r → ℤ}

private theorem identity_filtered (V : Variation (model P) r) :
    V.RationalFiltered V (fun _ => LinearEquiv.refl ℂ (Vec r)) := by
  have h (i j : Fin r) : ∃ q : ℚ, (q:ℂ) = (Pi.single j (1:ℂ) : Vec r) i := by
    exact ⟨if i = j then 1 else 0,by rw [Pi.single_apply]; split_ifs <;> simp⟩
  exact ⟨fun _ => h,fun _ => h,fun x => (V.openPatch _ _ (V.covers x)).mono fun _ ht => ⟨ht,ht,fun _ => rfl⟩,
    fun _ _ => Set.image_id _,fun _ _ => Set.image_id _⟩

theorem polynomial_comparison (C : Realization V A) (R : Realization V A')
    (hc : NormalSplit P A d) (hr : NormalSplit P A' d') :
    ∃ T : PolMat r, (∀ t, (evaluate T t).det ≠ 0) ∧
      (∀ i j, T i j ≠ 0 → ((T i j).natDegree:ℤ) ≤ d' i - d j) ∧
      ∀ x p, (evaluate T (coord x)).mulVec '' C.filtration x p = R.filtration x p := by
  let J := fun _ : AffineLine.Space P => LinearEquiv.refl ℂ (Vec r)
  have hJ : V.RationalFiltered V J := identity_filtered V
  obtain ⟨T,hT,ht⟩ := hc.comparison_bound hr (C.gauge_horizontal R J hJ)
  obtain ⟨S,hS,_⟩ := hr.comparison_bound hc (C.gauge_horizontal_inverse R J hJ)
  have he (t) (h : t ∉ P) : evaluate (S*T) t = 1 := by
    rw [evaluate_mul,show evaluate S t = _ from hS t h,show evaluate T t = _ from hT t h]
    exact C.gauge_inverse R J (of t h)
  refine ⟨T,?_,ht,fun x p => ?_⟩
  · intro t
    have h : evaluate (S*T) t = 1 := tendsto_nhds_unique_of_eventuallyEq
      ((frobenius_analytic (analytic_evaluate (S*T) t)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      tendsto_const_nhds ((eventually_off P t).mono fun z hz => he z hz)
    rw [evaluate_mul] at h
    exact Matrix.det_ne_zero_of_left_inverse h
  rw [show evaluate T (coord x) = _ from hT _ (coord_notMem x)]
  exact C.gauge_filtration R J hJ x p

theorem exists_adapted (x : punctured P) (R : Realization V A) (hn : NormalSplit P A d) :
    ∃ B : PolMat r, (∀ t, (evaluate B t).det ≠ 0) ∧ FlatForm.Adapted R (evaluate B) := by
  obtain ⟨_,_,C,_,_,B,_,hC,hB,_,hd⟩ := filtered_presentation V x
  obtain ⟨T,hT,_,he⟩ := polynomial_comparison C R hC hn
  refine ⟨T*B,fun t => ?_,fun y p => ?_⟩
  · rw [evaluate_mul,Matrix.det_mul]
    exact mul_ne_zero (hT t) (hd.basis t)
  rw [evaluate_mul,←he y p,hB y p]
  exact (columnSpace_mul ..).symm

end
end ZilberPink.Fuchsian.Infinitesimal.Equations
