import ZilberPink.RegionNearLinear

/-!
# Four real comparisons per complex coordinate
-/

namespace ZilberPink.Precision.RegionNear

open Set Function MvPolynomial Metric Coordinates Separation
noncomputable section

variable {n : ℕ}

def edge (b : ℕ) (a z : ℂ) : ℝ := Gaussian.rounded (b+3) ((a*z).re-2*(2^(b+3):ℝ)⁻¹)

theorem edge_bounds (b : ℕ) (a z : ℂ) :
    (a*z).re-3*(2^(b+3):ℝ)⁻¹ ≤ edge b a z ∧ edge b a z < (a*z).re := by
  have h := Gaussian.rounded_error (b+3) ((a*z).re-2*(2^(b+3):ℝ)⁻¹)
  rw [abs_le,one_div] at h
  have hh : 0 < (2^(b+3):ℝ)⁻¹ := by positivity
  unfold edge
  constructor <;> linarith only [h.1,h.2,hh]

theorem height_edge (b : ℕ) {a z : ℂ} (ha : a ∈ axes) (hz : ‖z‖ ≤ (2:ℝ)^b) :
    ∃ v : Gaussian.field, (v:ℂ) = edge b a z ∧ HeightLE v (3*(b+3)) := by
  have he : |(a*z).re| ≤ 2^b := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rwa [norm_mul,norm_axis ha,one_mul]
  have h₁ : (2^(b+3):ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have h₂ : 0 ≤ (2^(b+3):ℝ)⁻¹ := by positivity
  have hb : 1 ≤ (2:ℝ)^b := one_le_pow₀ (by norm_num)
  have hb' : (2:ℝ)^(b+3) = 2^b*8 := by rw [pow_add]; norm_num
  have hl := Gaussian.rounded_clear (b+3) ((a*z).re-2*(2^(b+3):ℝ)⁻¹) (by
    apply le_sub_iff_add_le.mp
    rw [abs_le] at he ⊢
    constructor <;> linarith only [h₁,h₂,he.1,he.2,hb,hb'])
  have h' := hl
  obtain ⟨v,hv,_⟩ := h'
  refine ⟨v,hv,?_⟩
  have h : Clear Gaussian.field (2^(b+3)) (b+3) (v:ℂ) := hv.symm ▸ hl
  exact (h.height (by positivity) le_rfl).mono (by omega)

def comparison (b : ℕ) (a : ℂ) (z : Vec n) (i : Fin n) : JetRing (n+n) :=
  C a * X (Fin.castAdd n i) - C (edge b a (z i):ℂ)

theorem comparison_eval (b : ℕ) (a : ℂ) (z v : Vec n) (i : Fin n) :
    (eval (RealSampling.pair v) (comparison b a z i)).re = (a*v i).re - edge b a (z i) := by
  simp only [comparison,map_sub,map_mul,eval_X,eval_C,RealSampling.pair,Fin.append_left,Complex.sub_re,Complex.ofReal_re]

def box (b : ℕ) (z : Vec n) : Finset (JetRing (n+n)) :=
  (axes ×ˢ Finset.univ).image (fun p : ℂ × Fin n => comparison b p.1 z p.2)

theorem box_tests (b : ℕ) {z : Vec n} (hz : ‖z‖ ≤ (2:ℝ)^b) :
    ∀ p ∈ box b z, p ∈ tests (Fin (n+n)) (Module.finrank ℚ Gaussian.field + 3*(b+3)+1) := by
  intro p hp
  obtain ⟨⟨a,i⟩,hai,rfl⟩ := Finset.mem_image.mp hp
  have ha := (Finset.mem_product.mp hai).1
  obtain ⟨v,hv,hh⟩ := height_edge b ha ((norm_le_pi_norm z i).trans hz)
  unfold comparison
  rw [← hv]
  exact axis_test ha _ hh

end
end ZilberPink.Precision.RegionNear
