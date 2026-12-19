import ZilberPink.YDClassical
import ZilberPink.YHCartan
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Complex linear combinations of real directional derivatives

The directions used below are twice the Wirtinger derivatives.
This choice matches the normalization by the sum of the two
real squared speeds.
-/

namespace ZilberPink.Energy.Dirichlet

open Filter
open scoped Topology ContDiff

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]

def Smooth (f : E → F) (x : E) : Prop := ∀ᶠ y in 𝓝 x, ContDiffAt ℝ ∞ f y

variable {x : E} {f g : E → F}

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem Smooth.at (h : Smooth f x) : ContDiffAt ℝ ∞ f x := h.self_of_nhds

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem Smooth.diff (h : Smooth f x) : DifferentiableAt ℝ f x := h.at.differentiableAt (by simp)

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem Smooth.near (h : Smooth f x) : ∀ᶠ y in 𝓝 x, Smooth f y := eventually_eventually_nhds.mpr h

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem Smooth.const (v : F) : Smooth (fun _ : E => v) x := Eventually.of_forall fun _ => contDiffAt_const

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem Smooth.add (hf : Smooth f x) (hg : Smooth g x) : Smooth (f + g) x :=
  (hf.and hg).mono fun _ h => h.1.add h.2

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem Smooth.sub (hf : Smooth f x) (hg : Smooth g x) : Smooth (f - g) x :=
  (hf.and hg).mono fun _ h => h.1.sub h.2

theorem Smooth.scale (hf : Smooth f x) (a : ℂ) : Smooth (a • f) x :=
  hf.mono fun _ h => h.const_smul a

def D (a : E) (f : E → F) (x : E) : F := fderiv ℝ f x a

def W (v : E × E) (f : E → F) : E → F := D v.1 f + Complex.I • D v.2 f

def bar (v : E × E) : E × E := (v.1,-v.2)

omit [NormedSpace ℝ E] in
@[simp] theorem bar_bar (v : E × E) : bar (bar v) = v := by simp [bar]

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem Smooth.D (hf : Smooth f x) (a : E) : Smooth (D a f) x :=
  hf.mono fun _ h => (h.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

theorem Smooth.W (hf : Smooth f x) (v : E × E) : Smooth (W v f) x :=
  (hf.D v.1).add ((hf.D v.2).scale Complex.I)

variable (v w : E × E)

omit [IsScalarTower ℝ ℂ F] in
theorem W_congr (he : f =ᶠ[𝓝 x] g) : W v f x = W v g x := by
  simp only [W,D,Pi.add_apply,Pi.smul_apply,he.fderiv_eq]

omit [IsScalarTower ℝ ℂ F] in
@[simp] theorem W_const (c : F) : W v (fun _ => c) x = 0 := by simp [W,D]

omit [IsScalarTower ℝ ℂ F] in
theorem W_add (hf : Smooth f x) (hg : Smooth g x) : W v (f+g) x = W v f x + W v g x := by
  simp only [W,D,Pi.add_apply,Pi.smul_apply,fderiv_add hf.diff hg.diff,ContinuousLinearMap.add_apply,smul_add]
  abel

omit [IsScalarTower ℝ ℂ F] in
theorem W_sub (hf : Smooth f x) (hg : Smooth g x) : W v (f-g) x = W v f x - W v g x := by
  simp only [W,D,Pi.add_apply,Pi.smul_apply,fderiv_sub hf.diff hg.diff,ContinuousLinearMap.sub_apply,smul_sub]
  abel

theorem W_scale (a : ℂ) (hf : Smooth f x) : W v (a • f) x = a • W v f x := by
  simp only [W,D,Pi.add_apply,Pi.smul_apply,fderiv_const_smul hf.diff,ContinuousLinearMap.smul_apply,smul_add]
  rw [smul_comm Complex.I a]

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] in
theorem D_comm (hf : Smooth f x) (a b : E) : D a (D b f) x = D b (D a f) x := by
  have hd := (hf.at.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have h (a b : E) : D a (D b f) x = fderiv ℝ (fderiv ℝ f) x a b := by
    let L := ContinuousLinearMap.apply ℝ F b
    change fderiv ℝ (L ∘ fderiv ℝ f) x a = _
    rw [(L.hasFDerivAt.comp x hd.hasFDerivAt).fderiv]
    rfl
  rw [h,h]
  exact second_derivative_symmetric_of_eventually (hf.near.mono fun _ hy => hy.diff.hasFDerivAt) hd.hasFDerivAt a b

theorem W_comm (hf : Smooth f x) : W v (W w f) x = W w (W v f) x := by
  have h (v w : E × E) : W v (W w f) x = W v (D w.1 f) x + Complex.I • W v (D w.2 f) x := by
    change W v (D w.1 f + Complex.I • D w.2 f) x = _
    rw [W_add v (hf.D _) ((hf.D _).scale _),W_scale v _ (hf.D _)]
  rw [h,h]
  simp only [W,Pi.add_apply,Pi.smul_apply,smul_add,D_comm hf v.1 w.1,D_comm hf v.2 w.1,
    D_comm hf v.1 w.2,D_comm hf v.2 w.2]
  abel

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {s t : E → A}

local instance : NormedAlgebra ℝ A := NormedAlgebra.restrictScalars ℝ ℂ A

theorem Smooth.mul (hs : Smooth s x) (ht : Smooth t x) : Smooth (s * t) x :=
  (hs.and ht).mono fun _ h => h.1.mul h.2

theorem W_mul (hs : Smooth s x) (ht : Smooth t x) :
    W v (s*t) x = W v s x * t x + s x * W v t x := by
  have h (a : E) : D a (s*t) x = s x * D a t x + D a s x * t x := by
    unfold D
    rw [fderiv_mul' hs.diff ht.diff]
    rfl
  simp only [W,Pi.add_apply,Pi.smul_apply,h,add_mul,mul_add,smul_mul_assoc,mul_smul_comm,smul_add]
  abel

end
end ZilberPink.Energy.Dirichlet
