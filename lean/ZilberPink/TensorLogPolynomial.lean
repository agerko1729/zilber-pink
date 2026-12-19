import ZilberPink.ACAFrame
import ZilberPink.CuspTensorTransport

/-!
# A polynomial identity on integer powers of unipotent matrices
-/

namespace ZilberPink.Coordinates.JointCusp

open Function Set Filter
open scoped Topology
noncomputable section

open Matrix NormedSpace HodgeMinors
open scoped Matrix.Norms.Elementwise
variable {k d r p q : ℕ} {w : ℤ} {a : Fin r → ℤ}
    {Q : Matrix (Fin r) (Fin r) ℚ} {N : Fin k → Mat r} {H : Vec k × Vec d → Mat r}

open Twist LogPolynomial

theorem form_agree_nat {f g : ℂ → ℂ} (hf : Form (fun _ z => f z)) (hg : Form (fun _ z => g z))
    (h : ∀ n : ℕ, f n = g n) (z : ℂ) : f z = g z := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  let e := (Pi.evalRingHom (fun _ : ℂ => ℂ) 0).comp coefficients.subtype
  have ea (v) : (a.map e).eval v = f v := by rw [Polynomial.eval_map];exact ha 0 v
  have eb (v) : (b.map e).eval v = g v := by rw [Polynomial.eval_map];exact hb 0 v
  have he : a.map e = b.map e := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono ?_
    rintro _ ⟨n,rfl⟩
    exact (ea _).trans ((h n).trans (eb _).symm)
  rw [← ea,← eb,he]

theorem tensor_pow (A : Mat r) (m : ℕ) : rep p q w (A^m) = rep p q w A ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ,rep_mul,ih,pow_succ]

theorem tensor_phase {A : Mat r} {B : Mat (size r p q w)}
    (hA : IsNilpotent A) (hB : IsNilpotent B) (he : rep p q w (exp A) = exp B) (z : ℂ) :
    rep p q w (phase A z) = phase B z := by
  ext i j
  apply form_agree_nat (f := fun t => rep p q w (phase A t) i j) (g := fun t => phase B t i j)
    ((Frame.exp_nilpotent hA).rho (idx r p q w i) (idx r p q w j)) (Frame.exp_nilpotent hB i j) _ z
  intro n
  simp only [phase,Nat.cast_smul_eq_nsmul ℂ,Matrix.exp_nsmul,tensor_pow,he]

end
end ZilberPink.Coordinates.JointCusp
