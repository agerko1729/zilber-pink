import ZilberPink.DiskMeasureCone

/-!
# Closure under positive real scaling
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction
noncomputable section

namespace MeasureConstruction

variable {n : ℕ} {f g : Vec n → ℝ} {d e : ℝ}

theorem Cone.scale (h : Cone d f) {B r : ℝ} (hB : 0 ≤ B) (hf : ∀ z, -B ≤ f z) (hr : 0 < r) :
    Cone (r*d) (fun z => r*f z) := by
  refine ⟨mul_nonneg hr.le h.1,fun ε he => ?_⟩
  let δ := (ε/2)/r
  have hδ : 0 < δ := div_pos (half_pos he) hr
  obtain ⟨m,hm⟩ := exists_nat_gt (max (1/r) (B/(ε/2)))
  obtain ⟨hm₁,hm₂⟩ := max_lt_iff.mp hm
  have hm' : 0 < m := Nat.cast_pos.mp ((one_div_pos.mpr hr).trans hm₁)
  let k := ⌊(m:ℝ)*r⌋₊
  have hk : 0 < k := Nat.floor_pos.mpr ((div_lt_iff₀ hr).mp hm₁).le
  have h₁ : (k:ℝ) ≤ m*r := Nat.floor_le (by positivity)
  have h₂ : (m:ℝ)*r < k+1 := Nat.lt_floor_add_one _
  have h₃ : k*δ ≤ (m:ℝ)*(ε/2) := calc
    _ ≤ (m:ℝ)*r*δ := by gcongr
    _ = _ := by rw [mul_assoc,show r*δ = ε/2 from mul_div_cancel₀ _ hr.ne']
  refine (h.2 δ hδ).scale hk hm' ?_ ?_
  · linarith only [mul_le_mul_of_nonneg_right h₁ h.1,h₃,mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) he.le]
  intro z
  have h₄ := mul_le_mul_of_nonneg_left (hf z) (sub_nonneg.mpr h₁)
  have h₅ := mul_le_mul_of_nonneg_right h₂.le hB
  linarith only [h₃,h₄,h₅,(div_lt_iff₀ (half_pos he)).mp hm₂]

theorem Admits.positive {M ρ a b : ℝ} (h : Positive f M ρ) (ha : Admits d (fun z => a+b*f z)) :
    0 ≤ d*M+a+b*ρ := by
  obtain ⟨l,m,p,hl,hm,hd,hp,hp',hh⟩ := ha
  have hl' : (0:ℝ) < l := Nat.cast_pos.mpr hl
  let r := (m:ℝ)/l
  have hr : (l:ℝ)*r = m := mul_div_cancel₀ _ hl'.ne'
  have he : Effective f (-(r*b)) (r*a) := by
    refine ⟨l,p,hl,hp,hp',fun z => (hh z).trans_eq ?_⟩
    rw [← hr]
    congr 1
    ring
  have h₁ := h.2.2.2 _ _ he
  have h₂ : -(m*b)*ρ ≤ l*M+m*a := by
    rw [← hr]
    linarith only [mul_le_mul_of_nonneg_left h₁ hl'.le]
  refine nonneg_of_mul_nonneg_right ?_ (Nat.cast_pos.mpr hm : (0:ℝ) < m)
  linarith only [h₂,mul_le_mul_of_nonneg_right hd h.1]

theorem Cone.positive {M ρ a b : ℝ} (h : Positive f M ρ) (ha : Cone d (fun z => a+b*f z)) :
    0 ≤ d*M+a+b*ρ := by
  by_contra! hn
  have he : 0 < M+1 := by linarith [h.1]
  let ε := -(d*M+a+b*ρ)/2/(M+1)
  have hp : 0 < ε := div_pos (half_pos (neg_pos.mpr hn)) he
  have h₁ := ha.2 ε hp
  rw [show (fun z => a+b*f z+ε) = (fun z => (a+ε)+b*f z) by funext; ring] at h₁
  have h₂ := h₁.positive h
  have h₃ : ε*(M+1) = -(d*M+a+b*ρ)/2 := div_mul_cancel₀ _ he.ne'
  linarith only [h₂,h₃,hn]

end MeasureConstruction
end
end ZilberPink.Precision.DiskMoments
