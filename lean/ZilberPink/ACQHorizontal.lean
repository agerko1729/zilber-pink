import ZilberPink.ACQPolar

/-!
# Horizontality on tensoring with the elliptic disk
-/

namespace ZilberPink.Coordinates.WeightEstimate

open Matrix HodgeSum PuncturedLine Filter
open scoped Topology

noncomputable section

variable {r : ℕ} {a : Fin r → ℤ} {w : ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : Mat r} {z : ℂ}

def adapted (z : ℂ) (B : Mat r) : Mat (r+r) := double z 0 1 B

private theorem add_step {p : ℤ} {x y : Vec r} (hx : x ∈ step a B (p-1)) (hy : y ∈ step a B p) :
    x+y ∈ step a B (p-1) := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  refine ⟨u+v,fun i hi => ?_,mulVec_add ..⟩
  change ¬p-1 ≤ a i at hi
  simp [hu i hi,hv i (show ¬p ≤ a i by omega)]

private theorem scale_step {p : ℤ} {x : Vec r} (hx : x ∈ step a B p) (t : ℂ) :
    t • x ∈ step a B p := FiniteMonodromy.columns_smul hx t

private theorem zero_step (a : Fin r → ℤ) (B : Mat r) (p : ℤ) : 0 ∈ step a B p :=
  ⟨0,fun _ _ => rfl,mulVec_zero _⟩

theorem step_adapted (hz : 0 < z.im) (a : Fin r → ℤ) {A B : Mat r}
    (h : ∀ p, step a A p = step a B p) (p : ℤ) :
    step (label a) (adapted z A) p = step (label a) (elliptic z B) p := by
  ext v
  simp only [adapted,elliptic,step_double,h]
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    let t := (star z - z)⁻¹ • y
    have ht : t ∈ step a B p := scale_step hy _
    have he : (star z-z) • t = y := smul_inv_smul₀ (im_ne hz) _
    refine ⟨x + (-1:ℂ) • t,add_step hx (scale_step ht _),t,ht,?_⟩
    unfold mix
    rw [← he]
    congr 1 <;> module
  rintro ⟨x,hx,y,hy,rfl⟩
  refine ⟨x+y,add_step hx hy,(star z-z) • y,scale_step hy _,?_⟩
  unfold mix
  congr 1 <;> module

private theorem adapted_frame {H F : Vec 1 → Mat r} (hz : 0 < z.im) (h : HorizontalFrame a H F) :
    HorizontalFrame (label a) (fun t => elliptic (center z t) (H t))
      (fun t => adapted (center z t) (F t)) := by
  let G := fun t => adapted (center z t) (F t)
  have hZ := analytic_center z
  have hG (i j) : AnalyticAt ℂ (fun t => G t i j) 0 := by
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [G,adapted,double,boxes_ll,boxes_lr,boxes_rl,boxes_rr,zero_smul,one_smul,
        Matrix.zero_apply,Matrix.smul_apply,smul_eq_mul]
    · exact h.analytic _ _
    · exact analyticAt_const
    · exact hZ.fun_mul (h.analytic _ _)
    · exact h.analytic _ _
  refine ⟨hG,?_,fun v j => ?_⟩
  · filter_upwards [h.flags,(tendsto_center z).eventually
      (Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hz))] with t ht ht'
    exact ⟨double_det ht.1 (by simp),step_adapted ht' a ht.2⟩
  let d := fderiv ℂ (center z) 0 v
  have hd : tangent G v = boxes (tangent F v) 0 (z • tangent F v + d • F 0) (tangent F v) := by
    ext i j
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
      simp only [tangent,G,adapted,double,boxes_ll,boxes_lr,boxes_rl,boxes_rr,zero_smul,one_smul,
        Matrix.zero_apply,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply]
    · simp
    rw [fderiv_fun_mul hZ.differentiableAt (h.analytic _ _).differentiableAt,center_zero]
    simp [d,mul_comm]
  change (tangent G v).col j ∈ step (label a) (adapted (center z 0) (F 0)) _
  rw [center_zero,adapted,step_double,hd]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · simp only [label,Fin.append_left,add_sub_cancel_right]
    refine ⟨(tangent F v).col j,h.horizontal v j,d • (F 0).col j,scale_step (column_mem_step a _ j) d,?_⟩
    ext i
    induction i using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat,mix]
  simp only [label,Fin.append_right]
  refine ⟨0,zero_step ..,(tangent F v).col j,h.horizontal v j,?_⟩
  ext i
  induction i using Fin.addCases <;> simp [-Fin.natAdd_eq_addNat,mix]

theorem elliptic_horizontal {H : ℂ → Mat r} (hz : 0 < z.im) (h : HorizontalAt w a Q H z) :
    HorizontalAt (w+1) (label a) (polar Q) (fun t => elliptic t (H t)) z := by
  obtain ⟨hB,F,hF⟩ := h
  exact ⟨elliptic_polarized hB hz,_,adapted_frame hz hF⟩

end
end ZilberPink.Coordinates.WeightEstimate
