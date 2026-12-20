import ZilberPink.NormalizedFlag

/-! Uniqueness of normalized splitting degrees and a uniform degree bound for polynomial flag frames. -/

namespace ZilberPink.Fuchsian.Infinitesimal.Equations
open Set Filter Coordinates AffineLine PathCover PlaneVariation LogDegree PlaneFlag
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {V : Variation (model P) r}
  {A A' : ℂ → Mat r} {d d' : Fin r → ℤ}

private theorem matching_degrees (C : Realization V A) (R : Realization V A')
    (hc : NormalSplit P A d) (hr : NormalSplit P A' d') :
    ∃ σ : Equiv.Perm (Fin r), ∀ i, d i ≤ d' (σ i) := by
  obtain ⟨T,hT,ht,_⟩ := polynomial_comparison C R hc hr
  have hn := hT 0
  rw [Matrix.det_apply'] at hn
  obtain ⟨σ,_,hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  refine ⟨σ,fun i => ?_⟩
  have he := Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul hσ) i (Finset.mem_univ i)
  change (T (σ i) i).eval 0 ≠ 0 at he
  have hh := ht (σ i) i (fun h => he (by simp [h]))
  omega

theorem normalized_degrees_unique (C : Realization V A) (R : Realization V A')
    (hc : NormalSplit P A d) (hr : NormalSplit P A' d') :
    ∃ σ : Equiv.Perm (Fin r), ∀ i, d i = d' (σ i) := by
  obtain ⟨σ,hσ⟩ := matching_degrees C R hc hr
  obtain ⟨τ,hτ⟩ := matching_degrees R C hr hc
  refine ⟨σ,fun i => le_antisymm (hσ i) (le_of_not_gt fun hi => ?_)⟩
  have hh := Finset.sum_lt_sum (fun j _ => hσ j) ⟨i,Finset.mem_univ i,hi⟩
  have hv := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hτ j)
  rw [Equiv.sum_comp] at hh hv
  exact hh.not_ge hv

theorem normalized_degrees_bound (R : Realization V A) (hn : NormalSplit P A d) (i : Fin r) :
    |d i| ≤ (r:ℤ) * (3*P.card+2) := by
  obtain ⟨D⟩ := (V.planeAtlas (line_curve P)).exists_splitting
  obtain ⟨σ,hσ⟩ := normalized_degrees_unique R (Global.realization D.frame) hn (normalSplit_of_splitting D)
  rw [hσ]
  exact degree_bound D _

theorem exists_adapted_bounded (R : Realization V A) (hn : NormalSplit P A d) :
    ∃ B : PolMat r, DegreeLE B (2*r*(3*P.card+2) + flagBound r P.card) ∧
      (∀ t, (evaluate B t).det ≠ 0) ∧ FlatForm.Adapted R (evaluate B) := by
  obtain ⟨D⟩ := (V.planeAtlas (line_curve P)).exists_splitting
  let C := Global.realization D.frame
  obtain ⟨T,hT,ht,he⟩ := polynomial_comparison C R (normalSplit_of_splitting D) hn
  have h : DegreeLE T (2*r*(3*P.card+2)) := by
    intro i j
    by_cases h₀ : T i j = 0
    · simp [h₀]
    have hi := (abs_le.mp (normalized_degrees_bound R hn i)).2
    have hj := (abs_le.mp (degree_bound D j)).1
    have hb : ((T i j).natDegree:ℤ) ≤ 2*(r:ℤ)*(3*P.card+2) := by linarith only [hi,hj,ht i j h₀]
    exact_mod_cast hb
  obtain ⟨B,hb,hB⟩ := FlagDegree.bounded_matches D
  refine ⟨T*B,h.mul hb,fun t => ?_,fun y p => ?_⟩
  · rw [evaluate_mul,Matrix.det_mul]
    exact mul_ne_zero (hT t) (hB.basis t)
  have hh : C.filtration y p = step V.label (evaluate B (coord y)) p :=
    (Global.filtration D.frame y p).trans (hB.steps _ (coord_notMem y) p).symm
  rw [evaluate_mul,←he y p,hh]
  exact (columnSpace_mul ..).symm

end
end ZilberPink.Fuchsian.Infinitesimal.Equations
