import ZilberPink.ENFiltration
import ZilberPink.PeriodFrame

/-!
# Holomorphic frames for endomorphisms

In the induced frame the logarithmic derivative acts by commutation
with the original logarithmic derivative. In particular it lowers
the filtration index by at most one.
-/

namespace ZilberPink.Coordinates.EndHodge

open Filter Segre
open scoped Topology

variable {r d : ℕ} {a : Fin r → ℤ} {B H : Vec d → Mat r}

theorem analytic_action_frame (hb : ∀ i j, AnalyticAt ℂ (fun t => B t i j) 0)
    (h0 : (B 0).det ≠ 0) (u v : Fin (r*r)) : AnalyticAt ℂ (fun t => action (B t) u v) 0 := by
  obtain ⟨i,j,rfl⟩ := exists_index u
  obtain ⟨k,l,rfl⟩ := exists_index v
  simp only [action_index]
  exact (hb _ _).fun_mul (analytic_inverse_frame hb h0 _ _)

theorem tangent_action_frame (hb : ∀ i j, AnalyticAt ℂ (fun t => B t i j) 0)
    (h0 : (B 0).det ≠ 0) (v : Vec d) :
    (action (B 0))⁻¹ * tangent (fun t => action (B t)) v =
      pair ((B 0)⁻¹ * tangent B v) 1 - pair 1 ((B 0)⁻¹ * tangent B v) := by
  let C := fun t => (B t)⁻¹
  have hc : ∀ i j, AnalyticAt ℂ (fun t => C t i j) 0 := analytic_inverse_frame hb h0
  have hu := isUnit_iff_ne_zero.mpr h0
  have hd : tangent (fun t => action (B t)) v =
      pair (tangent B v) (C 0) + pair (B 0) (tangent C v) := by
    ext x y
    obtain ⟨i,j,rfl⟩ := exists_index x
    obtain ⟨k,l,rfl⟩ := exists_index y
    simp only [Matrix.add_apply, pair_index, tangent, action_index]
    rw [fderiv_fun_mul (hb i k).differentiableAt (hc l j).differentiableAt]
    simp [C, mul_comm, add_comm]
  have he : (fun t => C t * B t) =ᶠ[𝓝 (0 : Vec d)] fun _ => 1 := by
    filter_upwards [(analytic_det_frame hb).continuousAt.eventually_ne h0] with t ht
    exact (B t).nonsing_inv_mul (isUnit_iff_ne_zero.mpr ht)
  have ht := tangent_congr_frame he v
  have hz : tangent (fun _ : Vec d => (1 : Mat r)) v = 0 := by ext; simp [tangent]
  rw [tangent_mul_frame hc hb, hz] at ht
  have ht' : tangent C v * B 0 = -((B 0)⁻¹ * tangent B v) := eq_neg_of_add_eq_zero_right ht
  rw [hd, ← action_inv h0, action, (B 0).nonsing_inv_nonsing_inv hu, mul_add, pair_mul,
    pair_mul, ht', show C 0 * B 0 = 1 from (B 0).nonsing_inv_mul hu]
  ext x y
  obtain ⟨i,j,rfl⟩ := exists_index x
  obtain ⟨k,l,rfl⟩ := exists_index y
  simp only [Matrix.sub_apply, Matrix.add_apply, pair_index, Matrix.neg_apply, mul_neg, sub_eq_add_neg]

theorem ad_lower_iff (a : Fin r → ℤ) (T : Mat r) (m : ℤ) (hm : m ≤ 0) :
    (∀ u v, label a u < label a v + m → (pair T 1 - pair 1 T) u v = 0) ↔
      ∀ i j, a i < a j + m → T i j = 0 := by
  constructor
  · intro h i j hij
    have hn : i ≠ j := by rintro rfl; omega
    have he := h (index i j) (index j j) (by simp only [label_index]; omega)
    simpa [Matrix.one_apply, hn] using he
  · intro h u v hv
    obtain ⟨i,j,rfl⟩ := exists_index u
    obtain ⟨k,l,rfl⟩ := exists_index v
    simp only [label_index] at hv
    simp only [Matrix.sub_apply, pair_index, Matrix.one_apply]
    have h₁ : T i k * (if l = j then 1 else 0) = 0 := by
      by_cases he : l = j
      · subst l; rw [h i k (by omega), zero_mul]
      · rw [if_neg he, mul_zero]
    have h₂ : (if i = k then 1 else 0) * T l j = 0 := by
      by_cases he : i = k
      · subst k; rw [h l j (by omega), mul_zero]
      · rw [if_neg he, zero_mul]
    rw [h₁, h₂, sub_self]

theorem horizontalFrame (hb : HorizontalFrame a H B) (hH : ∀ᶠ t in 𝓝 0, (H t).det ≠ 0) :
    HorizontalFrame (label a) (fun t => action (H t)) (fun t => action (B t)) where
  analytic := analytic_action_frame hb.analytic hb.flags.self_of_nhds.1
  flags := (hb.flags.and hH).mono fun _ h => ⟨action_det_ne h.1.1, step_eq h.1.1 h.2 h.1.2⟩
  horizontal v j := by
    have h0 := hb.flags.self_of_nhds.1
    apply (mem_step_iff _ _ (isUnit_iff_ne_zero.mpr (action_det_ne h0)) _ _).mpr
    intro i hi
    change ((action (B 0))⁻¹ * tangent (fun t => action (B t)) v) i j = 0
    rw [tangent_action_frame hb.analytic h0]
    refine (ad_lower_iff a _ (-1) (by omega)).mpr ?_ i j (by omega)
    intro k l h
    exact (mem_step_iff a _ (isUnit_iff_ne_zero.mpr h0) _ _).mp (hb.horizontal v l) k (by omega)

end ZilberPink.Coordinates.EndHodge
