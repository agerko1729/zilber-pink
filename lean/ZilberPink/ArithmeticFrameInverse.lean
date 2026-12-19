import ZilberPink.ArithmeticFrameRatio
import ZilberPink.RegularMatrix

namespace ZilberPink.ArithmeticFrame

open Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover
variable {P : Finset ℂ} {n m : ℕ} {M : Model P n} {h : M.IsArithmetic}

namespace Regular
variable {f g : M.Ω → ℂ}

theorem mul (hf : Regular M f) (hg : Regular M g) : Regular M (fun x => f x*g x) := by
  intro x
  obtain ⟨p,q,hq,he⟩ := hf x
  obtain ⟨a,b,hb,ht⟩ := hg x
  exact ⟨p*a,q*b,by rw [map_mul];exact mul_ne_zero hq hb,
    fun y => by rw [map_mul,map_mul,he,ht,mul_mul_mul_comm]⟩

theorem inv (hf : Regular M f) (hn : ∀ x, f x ≠ 0) : Regular M (fun x => (f x)⁻¹) := by
  intro x
  obtain ⟨p,q,hq,he⟩ := hf x
  exact ⟨q,p,by rw [he];exact mul_ne_zero (hn _) hq,
    fun y => by rw [he,inv_mul_cancel_left₀ (hn _)]⟩

theorem add (hf : Regular M f) (hg : Regular M g) : Regular M (fun x => f x+g x) := by
  intro x
  obtain ⟨p,q,hq,he⟩ := hf x
  obtain ⟨a,b,hb,ht⟩ := hg x
  exact ⟨p*b+a*q,q*b,by rw [map_mul];exact mul_ne_zero hq hb,
    fun y => by rw [map_add,map_mul,map_mul,map_mul,he,ht];ring⟩

theorem sum {I : Type*} {u : I → M.Ω → ℂ} (s : Finset I) (hu : ∀ i, Regular M (u i)) :
    Regular M (fun x => ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun _ => ⟨0,1,by simp,by simp⟩
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using (hu i).add ih

end Regular

namespace Good
open MvPolynomial

theorem polynomial {I : Type} {u : M.Ω → I → ℂ} (hu : ∀ i, Good h (fun x => u x i))
    (p : MvPolynomial I K) : Good h (fun x => eval₂Hom inc (u x) p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simpa using const h a
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp => simpa using hp.mul (hu i)

variable {A : M.Ω → Matrix (Fin m) (Fin m) ℂ}

theorem matrixFunction (hA : ∀ i j, Good h (fun x => A x i j)) :
    Good h (fun x => (A x).det) ∧ ∀ i j, Good h (fun x => (A x).adjugate i j) := by
  let X := Matrix.mvPolynomialX (Fin m) (Fin m) K
  let u := fun (x : M.Ω) (ij : Fin m × Fin m) => A x ij.1 ij.2
  let f := fun x => eval₂Hom inc (u x)
  have hu (ij : Fin m × Fin m) : Good h (fun x => u x ij) := hA _ _
  have he (x) : (f x).mapMatrix X = A x := Matrix.mvPolynomialX_map_eval₂ inc (A x)
  have hd (x) : f x X.det = (A x).det := by rw [(f x).map_det,he]
  have ha (x) : (f x).mapMatrix X.adjugate = (A x).adjugate := by rw [(f x).map_adjugate,he]
  constructor
  · rw [← funext hd]
    exact polynomial hu _
  intro i j
  rw [← funext (fun x => congrArg (fun H => H i j) (ha x))]
  exact polynomial hu _

theorem matrixInverse (hA : ∀ i j, Good h (fun x => A x i j)) (hd : ∀ x, (A x).det ≠ 0)
    (i j : Fin m) : Regular M (fun x => (A x)⁻¹ i j) := by
  simp only [Matrix.inv_def,_root_.Ring.inverse_eq_inv,Matrix.smul_apply,smul_eq_mul]
  exact ((matrixFunction hA).1.regular.inv hd).mul (((matrixFunction hA).2 i j).regular)

end Good
end
end ZilberPink.ArithmeticFrame
