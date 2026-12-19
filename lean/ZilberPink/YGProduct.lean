import ZilberPink.YGRegular
import ZilberPink.YDCutoffDifferential

/-!
# Product cutoffs in a planar atlas
-/

namespace ZilberPink.Energy.PlaneAtlas

open Set Filter Function
open scoped Topology

noncomputable section

variable {Ω : Type*} [TopologicalSpace Ω] (A : PlaneAtlas Ω)

def test (K : ℝ) (ψ : ℂ → ℝ) (e : Ω → ℝ) (x : Ω) : ℝ :=
  ψ (A.proj x) * Cutoff.energy K (Real.log (e x))

variable {A} {ψ ρ : ℂ → ℝ} {e : Ω → ℝ} {x : Ω}

theorem regular_test (hψ : A.Regular (ψ ∘ A.proj)) (he : A.Regular e) (he' : ∀ x, 0 < e x) (K : ℝ) :
    A.Regular (A.test K ψ e) :=
  fun i => Cutoff.local_test (hψ i) (he i) (fun _ _ => he' _) K

theorem differential_bound (hψ : A.DiffAt (ψ ∘ A.proj) x) (he : A.DiffAt e x)
    (hp : 0 < e x) (hb : ψ (A.proj x) ∈ Icc 0 1) (hr : 0 < ρ (A.proj x))
    (hd : ‖A.diff (Real.log ∘ e) x‖ ≤ ρ (A.proj x)) (K : ℝ) :
    - A.diff (A.test K ψ e) x (A.grad (Weak.potential ∘ e) x) ≤
      (Cutoff.psiGrad ψ ρ (A.proj x) + |deriv (Cutoff.energy K) (Real.log (e x))|) *
      (e x / (1+e x)^2) * (ρ (A.proj x))^2 := by
  let T := A.chart x
  let v := e ∘ T.lift
  let b := (ψ ∘ A.proj) ∘ T.lift
  have hv : v (A.proj x) = e x := congrArg e (T.recover (A.mem x))
  have hv' : b (A.proj x) = ψ (A.proj x) := congrArg (ψ ∘ A.proj) (T.recover (A.mem x))
  have hh := Cutoff.differential_bound (ψ := b) (e := v) (ρ := ρ) hψ he
    (hv.symm ▸ hp) (hv'.symm ▸ hb) hr hd K
  have hdiff : fderiv ℝ b (A.proj x) = fderiv ℝ ψ (A.proj x) := diff_proj ψ x
  rw [Cutoff.chiGrad,Cutoff.psiGrad,hv,hdiff] at hh
  exact hh

end
end ZilberPink.Energy.PlaneAtlas
