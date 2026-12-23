import ZilberPink.LegendreAbsoluteEnd

/-!
# Equality of the embedded quadratic period fields at conjugate parameters
-/

/-!
## The elliptic quadratic slope and its Galois conjugates
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open PlaneGraph
namespace Absolute

variable (σ : ℂ ≃+* ℂ) {x : ℂ} (hx : x ∉ twice) {T : Mat 2}

include hx in
theorem eigenvalue (h : Matches T (slope x) (slope x)) :
    deRhamMap x x T 0 0 = T 1 0 * slope x + T 1 1 := by
  let F := PlaneGraph.frame x x
  let z := T 1 0 * slope x + T 1 1
  have he : F 0 0 = slope x * F 1 0 := rfl
  have hu (i : Fin 2) : (T*F) i 0 = z * F i 0 := by
    rw [Matrix.mul_apply,Fin.sum_univ_two,he]
    fin_cases i
    · change T 0 0 * (slope x * F 1 0) + T 0 1 * F 1 0 = z * F 0 0
      rw [he]
      unfold z Matches at *
      linear_combination F 1 0 * h
    · change T 1 0 * (slope x * F 1 0) + T 1 1 * F 1 0 = z * F 1 0
      unfold z
      ring
  change (F⁻¹*T*F) 0 0 = z
  rw [mul_assoc,Matrix.mul_apply,Fin.sum_univ_two,hu,hu]
  have hg : (F⁻¹ * F) 0 0 = 1 := by
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (PlaneGraph.det_frame hx))]
    rfl
  rw [Matrix.mul_apply,Fin.sum_univ_two] at hg
  linear_combination z * hg

include hx in
theorem conjugate_eigenvalue (ht : Rational T) (h : Matches T (slope x) (slope x)) :
    σ (T 1 0 * slope x + T 1 1) = twist σ x x T 1 0 * slope (σ x) + twist σ x x T 1 1 := by
  have he := eigenvalue (off σ hx) (endomorphism σ hx ht h).2
  rw [comparison_twist σ hx hx] at he
  change σ (deRhamMap x x T 0 0) = _ at he
  rwa [eigenvalue hx h] at he

theorem conjugate_slope (h : x ∈ exceptional) :
    ∃ a b : ℚ, a ≠ 0 ∧ σ (slope x) = (a:ℂ)*slope (σ x)+b := by
  have hx : x ∉ twice := by simp [twice,h.1,h.2.1]
  obtain ⟨u,v,e,he,hq⟩ := PeriodSquare.fixed_matrix (positive hx) h.2.2
  have hm : Matches e.l (slope x) (slope x) := by
    simpa [Matches,he,pow_two] using hq.symm
  have ht := (endomorphism σ hx e.l_rat hm).1
  obtain ⟨a,ha⟩ := ht 1 0
  obtain ⟨b,hb⟩ := ht 1 1
  have hz := conjugate_eigenvalue σ hx e.l_rat hm
  rw [← ha,← hb,he] at hz
  have hh : σ (slope x) = (a:ℂ)*slope (σ x)+b := by simpa using hz
  refine ⟨a,b,?_,hh⟩
  intro h₀
  rw [h₀,Rat.cast_zero,zero_mul,zero_add,← map_ratCast σ b] at hh
  have hp := positive hx
  rw [σ.injective hh] at hp
  exact lt_irrefl (0:ℝ) hp

theorem affine_slope (h : x ∈ exceptional) :
    ∃ a b : ℚ, a ≠ 0 ∧ slope x = (a:ℂ)*slope (σ x)+b := by
  obtain ⟨a,b,ha,he⟩ := conjugate_slope σ h
  obtain ⟨c,d,hd⟩ := h.2.2
  change (slope x)^2 = (c:ℂ)*slope x+d at hd
  have hh := congrArg σ hd
  simp only [map_pow,map_mul,map_add,map_ratCast] at hh
  have hu : (σ (slope x)-slope x)*(σ (slope x)+slope x-c) = 0 := by
    linear_combination hh-hd
  rcases mul_eq_zero.mp hu with hp | hp
  · exact ⟨a,b,ha,(sub_eq_zero.mp hp).symm.trans he⟩
  refine ⟨-a,c-b,neg_ne_zero.mpr ha,?_⟩
  push_cast
  linear_combination hp - he

end Absolute
end
end ZilberPink.Legendre

/-! ## Comparison of the period fields -/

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
