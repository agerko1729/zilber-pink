import ZilberPink.DiskGaugeRule
import ZilberPink.DiskFlowFinite

/-!
# Polynomial dependence of the residuals on coefficient germs and gauges
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace FilteredLine

namespace DifferentialTests

open MvPolynomial
variable {Y I : Type} {L : I → Y → ℂ → ℂ} {x : ℂ} {u v : Y → ℂ → ℂ}

variable {r : ℕ} {F G : Y → ℂ → Mat r} {A B : Y → Data r} {U W : Y → ℂ → Vec r}

def MatGen (L : I → Y → ℂ → ℂ) (x : ℂ) (F : Y → ℂ → Mat r) :=
  ∀ i j, Generated L x (fun y t => F y t i j)
def VecGen (L : I → Y → ℂ → ℂ) (x : ℂ) (U : Y → ℂ → Vec r) :=
  ∀ i, Generated L x (fun y t => U y t i)
def DataGen (L : I → Y → ℂ → ℂ) (x : ℂ) (A : Y → Data r) := ∀ i, MatGen L x (fun y => A y i)

theorem VecGen.const (w : Vec r) : VecGen L x (fun _ _ => w) := fun _ => Generated.const _

theorem MatGen.mul (hf : MatGen L x F) (hg : MatGen L x G) : MatGen L x (fun y t => F y t * G y t) :=
  fun i j => Generated.sum fun k => (hf i k).mul (hg k j)

theorem MatGen.action (hf : MatGen L x F) (hu : VecGen L x U) : VecGen L x (fun y t => (F y t).mulVec (U y t)) :=
  fun i => Generated.sum fun k => (hf i k).mul (hu k)

theorem DataGen.op (ha : DataGen L x A) (hu : VecGen L x U) (hw : VecGen L x W) :
    VecGen L x (fun y t => bracket (A y) t (U y t) (W y t)) := by
  intro i
  simp only [bracket,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Generated.sum fun k => (hu k).mul ((ha (some k)).action hw i)

variable (a : Fin r → ℤ) (ha : DataGen L x A) (hb : DataGen L x B) (hf : MatGen L x F) (hg : MatGen L x G)
include ha hb hf hg

theorem gen_residual (q : Rule r) : Generated L x (fun y t => residual a (A y) (B y) (F y) (G y) t q) := by
  cases q with
  | coeff i j =>
    by_cases h : a i < a j
    · simpa only [residual,if_pos h] using hf i j
    simpa only [residual,if_neg h] using (Generated.const (L := L) (x := x) 0)
  | inverse i j => exact (hg.mul hf i j).sub (Generated.const _)
  | operation u v i =>
    exact (hf.action (ha.op (VecGen.const u) (VecGen.const v)) i).sub
      (hb.op (hf.action (VecGen.const u)) (hf.action (VecGen.const v)) i)

theorem gen_defects (q : Bool × Rule r) : Generated L x (fun y => defects a (A y) (B y) (F y) (G y) q) := by
  rcases q with ⟨(_|_),q⟩
  · exact gen_residual a hb ha hg hf q
  exact gen_residual a ha hb hf hg q

end DifferentialTests

end FilteredLine
end
end ZilberPink.Fuchsian
