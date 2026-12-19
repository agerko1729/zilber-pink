import ZilberPink.ABIAlgebra
import ZilberPink.ABIProbe
import ZilberPink.ABIRatio

/-!
# Low rational expressions for the two differential equations
-/

namespace ZilberPink.Coordinates.Jets.Probe

open Filter Precision JetFamily Locus MvPolynomial Separation Variation.ArithmeticPatch
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {n r j : ℕ}
local notation "ν" => n+r*r
variable {s : Finset (Fin (n+r*r))} {p : ℕ → PolyField (n+r*r)} {R : Rows n r}
    {l : Filter ℕ} {u : ℕ → ℕ} (hu : Tendsto u l atTop)
    (hp : ∀ i, LowHeight l u (fun a => p a i)) (v : Fin (n+r*r) → Fin j)

local notation "β" => Probe s p R
local notation "ξ" => (fun b : Probe s p R => Probe.base b v)
local notation "Θ" => (fun b : Probe s p R => fun t => framePack r (Probe.frame b v t))
local notation "E" => JetFamily.Expr l u Probe.index (fun b : Probe s p R => Probe.base b v) (fun b : Probe s p R => fun t => framePack r (Probe.frame b v t))

include hu hp in
private theorem base_expr (i : Fin ν) : E (fun b t => fderiv ℂ (b.base v) t 1 i) := by
  let J := fun (b : β) t => atPoint (p b.index) (b.base v t)
  have hJ (i k) : E (fun b t => J b t i k) := Expr.polynomial ((hp i).pderiv hu k)
  have hd (b : β) : (J b 0).det ≠ 0 := by
    rw [show J b 0 = atPoint (p b.index) (b.base v 0) from rfl,b.base_zero]
    exact b.chart.det
  have hV (k) : E (fun _ _ => mask s (grid v) k) := Expr.const hu (mask_grid s v k)
  have h : E (fun b t => (J b t)⁻¹.mulVec (mask s (grid v)) i) :=
    Expr.mat_mulVec hu (Expr.mat_inv hu hJ hd) hV i
  exact h.congr fun b => (b.base_velocity v).mono fun _ h => (congrFun h i).symm

include hu hp in
private theorem rows_expr (i k : Fin r) :
    E (fun b t => R.value (b.base v t) (fderiv ℂ (b.base v) t 1) i k) := by
  have hA (i k) : E (fun b t => (R.A.map (eval (b.base v t))) i k) :=
    Expr.polynomial (lowHeight_const hu (R.algA i k))
  have hB : E (fun b t => eval (b.base v t) R.B) := Expr.polynomial (lowHeight_const hu R.algB)
  have hD (b : β) : eval (b.base v 0) R.B ≠ 0 := by rw [b.base_zero,← b.chart.center]; exact b.valid.regular
  have hV : E (fun b t => ((R.A.map (eval (b.base v t))).mulVec (fderiv ℂ (b.base v) t 1)) (finProdFinEquiv (i,k))) :=
    Expr.mat_mulVec hu hA (base_expr hu hp v) _
  exact (hB.inv hD).mul hV

include hu hp in
private theorem entry_expr (i k : Fin r) : E (fun b => deriv (fun t => b.frame v t i k)) := by
  have hS (i k) : E (fun b t => FrameTuple.matrix n r (b.base v t) i k) := by
    simpa only [eval_X,FrameTuple.matrix] using
      (Expr.polynomial (a := Probe.index) (x := ξ) (T := Θ) (lowHeight_X hu (Fin.natAdd n (finProdFinEquiv (i,k)))))
  have hD (b : β) : (FrameTuple.matrix n r (b.base v 0)).det ≠ 0 := by
    rw [b.base_zero,← b.chart.center]
    exact b.valid.frame
  have hT (i k) : E (fun b t => b.frame v t i k) := by
    simpa only [framePack_index] using
      (Expr.entry (l := l) (u := u) (a := Probe.index) (x := ξ) (T := Θ) (finProdFinEquiv (i,k)))
  have h : E (fun b t => ((FrameTuple.matrix n r (b.base v t))⁻¹ * R.value (b.base v t) (fderiv ℂ (b.base v) t 1) *
      b.frame v t) i k) :=
    Expr.mat_mul hu (Expr.mat_mul hu (Expr.mat_inv hu hS hD) (rows_expr hu hp v)) hT i k
  exact (h.neg hu).congr fun b => (b.frame_velocity v i k).mono fun _ h => h.symm

include hu hp in
theorem system : JetFamily.System l u Probe.index ξ Θ := by
  refine ⟨hu,fun b => b.base_analytic v,fun b i => ?_,base_expr hu hp v,fun i => ?_⟩
  · exact analyticAt_pi_iff.mp (((framePack r).analyticAt _).comp (b.frame_analytic v)) i
  obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective i
  simpa only [framePack_index] using entry_expr (s := s) (R := R) hu hp v i k

include hu in
theorem start (i : Fin (r*r)) :
    Ratio l u Probe.index Probe.center (fun b : β => framePack r (b.frame v 0) i) := by
  obtain ⟨⟨i,k⟩,rfl⟩ := finProdFinEquiv.surjective i
  simp only [frame_zero,framePack_index,Matrix.one_apply]
  split
  · exact Ratio.one hu
  exact Ratio.zero hu

end
end ZilberPink.Coordinates.Jets.Probe
