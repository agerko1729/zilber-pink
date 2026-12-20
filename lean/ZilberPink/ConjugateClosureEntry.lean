import ZilberPink.LogDegreeGauge
import ZilberPink.EulerDerivative
import ZilberPink.Twist
import ZilberPink.ArithmeticAutomorphism

/-!
# Integral polynomial entries and their first derivatives
-/

namespace ZilberPink.Fuchsian.TensorAction

open Matrix Coordinates Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r s : ℕ}

inductive IntegralEntry : (Mat r → ℂ) → Prop
  | const (n : ℤ) : IntegralEntry (fun _ => (n:ℂ))
  | matrix (i j : Fin r) : IntegralEntry (fun X => X i j)
  | add {f g} : IntegralEntry f → IntegralEntry g → IntegralEntry (fun X => f X + g X)
  | mul {f g} : IntegralEntry f → IntegralEntry g → IntegralEntry (fun X => f X * g X)

namespace IntegralEntry

variable {f : Mat r → ℂ}

theorem prod {ι : Type} (t : Finset ι) (f : ι → Mat r → ℂ) (h : ∀ i ∈ t, IntegralEntry (f i)) :
    IntegralEntry (fun X => ∏ i ∈ t, f i X) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using IntegralEntry.const (r:=r) 1
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem analytic (h : IntegralEntry f) (X : Mat r) : AnalyticAt ℂ f X := by
  induction h with
  | const _ => exact analyticAt_const
  | matrix i j => exact (LogDegree.entry i j).analyticAt X
  | add _ _ ha hb => exact ha.add hb
  | mul _ _ ha hb => exact ha.mul hb

theorem mero (h : IntegralEntry f) {U : ℂ → Mat r} {z : ℂ} (hu : MeromorphicAt U z) :
    MeromorphicAt (f ∘ U) z := by
  induction h with
  | const _ => exact MeromorphicAt.const _ _
  | matrix i j =>
    obtain ⟨n,hn⟩ := hu
    exact ⟨n,LogDegree.analytic_entry hn i j⟩
  | add _ _ ha hb => exact ha.add hb
  | mul _ _ ha hb => exact ha.mul hb

theorem map (h : IntegralEntry f) (σ : ArithmeticAut) (X : Mat r) :
    σ (f X) = f (σ.toRingHom.mapMatrix X) := by
  induction h with
  | const _ => exact map_intCast σ _
  | matrix _ _ => rfl
  | add _ _ ha hb => simp only [map_add,ha,hb]
  | mul _ _ ha hb => simp only [map_mul,ha,hb]

theorem map_one (h : IntegralEntry f) (σ : ArithmeticAut) : σ (f 1) = f 1 := by
  rw [h.map, _root_.map_one]

theorem dmap (h : IntegralEntry f) (σ : ArithmeticAut) (X : Mat r) :
    σ (fderiv ℂ f 1 X) = fderiv ℂ f 1 (σ.toRingHom.mapMatrix X) := by
  induction h with
  | const _ => simp
  | matrix i j =>
    change σ (fderiv ℂ (LogDegree.entry i j) 1 X) = fderiv ℂ (LogDegree.entry i j) 1 _
    rw [ContinuousLinearMap.fderiv]
    rfl
  | @add f g a b ha hb =>
    erw [fderiv_fun_add (a.analytic 1).differentiableAt (b.analytic 1).differentiableAt]
    change σ (fderiv ℂ f 1 X + fderiv ℂ g 1 X) = fderiv ℂ f 1 _ + fderiv ℂ g 1 _
    rw [map_add,ha,hb]
  | @mul f g a b ha hb =>
    erw [fderiv_fun_mul (a.analytic 1).differentiableAt (b.analytic 1).differentiableAt]
    change σ (f 1 * fderiv ℂ g 1 X + g 1 * fderiv ℂ f 1 X) = f 1 * fderiv ℂ g 1 _ + g 1 * fderiv ℂ f 1 _
    rw [map_add,map_mul,map_mul,ha,hb,a.map_one,b.map_one]

theorem rep (m k : ℕ) (w : ℤ) (i j : Fin (Twist.size r m k w)) :
    IntegralEntry (fun A : Mat r => Twist.rep m k w A i j) := by
  have hp (p q : Option (Fin r)) : IntegralEntry (fun A : Mat r => Tensor.pad A p q) := by
    cases p <;> cases q
    · simpa [Tensor.pad] using IntegralEntry.const (r:=r) 1
    · simpa [Tensor.pad] using IntegralEntry.const (r:=r) 0
    · simpa [Tensor.pad] using IntegralEntry.const (r:=r) 0
    exact IntegralEntry.matrix _ _
  change IntegralEntry (fun A : Mat r => Tensor.rho m k A _ _)
  unfold Tensor.rho Plucker.power
  apply IntegralEntry.prod
  intro l _
  unfold Stack.block
  split
  · exact IntegralEntry.prod _ _ fun _ _ => hp _ _
  simpa using IntegralEntry.const (r:=r) 0

end IntegralEntry
end
end ZilberPink.Fuchsian.TensorAction
