import ZilberPink.LegendreAbsoluteSlope

/-!
# Equality of the embedded quadratic period fields at conjugate parameters
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open PlaneGraph
namespace Absolute

def cmField (x : ℂ) : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ {slope x}

theorem periodMatch_conjugate (σ : ℂ ≃+* ℂ) {x : ℂ} (h : x ∈ exceptional) : PeriodMatch x (σ x) := by
  have hx : x ∉ twice := by simp [twice,h.1,h.2.1]
  obtain ⟨a,b,_,he⟩ := affine_slope σ h
  let A : Matrix (Fin 2) (Fin 2) ℚ := !![1,-b;0,a]
  let T := A.map (Rat.castHom ℂ)
  have ht : Rational T := fun i j => ⟨A i j,rfl⟩
  have hm : Matches T (slope x) (slope (σ x)) := by
    simp [Matches,T,A,he,mul_comm]
  obtain hz | ⟨e,hT⟩ := hm.zero_or_iso (positive hx).ne' (positive (off σ hx)).ne' ht
  · have hz' := congrArg (fun U : Mat 2 => U 0 0) hz
    simp [T,A] at hz'
  exact ⟨e,hT.symm ▸ hm⟩

private theorem field_le {x y : ℂ} (h : PeriodMatch x y) : cmField y ≤ cmField x := by
  obtain ⟨e,he⟩ := h
  change Matches e.l (slope x) (slope y) at he
  let K := cmField x
  have hk : slope x ∈ K := IntermediateField.subset_adjoin ℚ _ (mem_singleton _)
  have hh (i j : Fin 2) : e.l i j ∈ K := by
    obtain ⟨q,hq⟩ := e.l_rat i j
    rw [← hq]
    exact K.algebraMap_mem q
  apply IntermediateField.adjoin_simple_le_iff.mpr
  have hv : slope y = (e.l 0 0 * slope x + e.l 0 1) / (e.l 1 0 * slope x + e.l 1 1) :=
    (eq_div_iff (he.denom_ne e.det_left_ne_zero)).mpr he.symm
  rw [hv]
  exact K.div_mem (K.add_mem (K.mul_mem (hh 0 0) hk) (hh 0 1)) (K.add_mem (K.mul_mem (hh 1 0) hk) (hh 1 1))

theorem cmField_eq_of_match {x y : ℂ} (h : PeriodMatch x y) : cmField x = cmField y := by
  have ht : PeriodMatch y x := by
    obtain ⟨e,he⟩ := h
    exact ⟨e⁻¹,show Matches e.v _ _ from Matrix.inv_eq_right_inv e.lv ▸ he.inverse⟩
  exact le_antisymm (field_le ht) (field_le h)

theorem cmField_conjugate (σ : ℂ ≃+* ℂ) {x : ℂ} (h : x ∈ exceptional) : cmField (σ x) = cmField x :=
  (cmField_eq_of_match (periodMatch_conjugate σ h)).symm

open Polynomial

theorem cmField_finrank {x : ℂ} (h : x ∈ exceptional) : Module.finrank ℚ (cmField x) = 2 := by
  obtain ⟨a,b,he⟩ := h.2.2
  let z := slope x
  change z^2 = (a:ℂ)*z+b at he
  let q : Polynomial ℚ := C a * X + C b
  let p := X^2-q
  have hd : q.natDegree ≤ 1 := by unfold q; compute_degree!
  have hm : p.Monic := (monic_X_pow _).sub_of_left (degree_lt_degree (by rw [natDegree_X_pow]; omega))
  have hd' : p.natDegree ≤ 2 := by
    apply (natDegree_sub_le _ _).trans
    rw [natDegree_X_pow]
    exact max_le le_rfl (by omega)
  have hz : aeval z p = 0 := by simp [p,q,he]
  have hi : IsIntegral ℚ z := ⟨p,hm,hz⟩
  change Module.finrank ℚ (IntermediateField.adjoin ℚ {z}) = 2
  rw [IntermediateField.adjoin.finrank hi]
  refine le_antisymm ((natDegree_le_of_dvd (minpoly.dvd ℚ z hz) hm.ne_zero).trans hd')
    ((minpoly.two_le_natDegree_iff hi).mpr ?_)
  rintro ⟨r,hr⟩
  have hp : 0 < z.im := positive (by simp [twice,h.1,h.2.1])
  rw [← hr] at hp
  exact lt_irrefl (0:ℝ) hp

end Absolute
end
end ZilberPink.Legendre
