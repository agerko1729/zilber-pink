import ZilberPink.HiggsScalarFirst
import ZilberPink.LogDegreeGauge

/-!
# Coefficient derivatives of regular matrices
-/

namespace ZilberPink.ArithmeticDerivation

open Coordinates Matrix Filter Fuchsian
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r : ℕ} (δ : ArithmeticDerivation)

def mat (B : Mat r) : Mat r := fun i j => δ (B i j)

theorem mat_zero : δ.mat (0 : Mat r) = 0 := by ext; exact map_zero δ
theorem mat_one : δ.mat (1 : Mat r) = 0 := by
  ext i j
  simp only [mat,one_apply]
  split_ifs <;> simp

theorem mat_add (A B : Mat r) : δ.mat (A+B) = δ.mat A + δ.mat B := by ext; exact map_add δ _ _
theorem mat_sub (A B : Mat r) : δ.mat (A-B) = δ.mat A - δ.mat B := by ext; exact map_sub δ _ _

theorem mat_mul (A B : Mat r) : δ.mat (A*B) = δ.mat A * B + A * δ.mat B := by
  ext i j
  simp only [Matrix.add_apply,Matrix.mul_apply,mat,map_sum,δ.leibniz,smul_eq_mul,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem mat_smul {t : ℂ} (ht : IsAlgebraic ℚ t) (A : Mat r) : δ.mat (t • A) = t • δ.mat A := by
  ext i j
  simp only [mat,Matrix.smul_apply,smul_eq_mul,δ.leibniz,δ.kills ht,mul_zero,add_zero]

theorem mat_inv {A : Mat r} (hA : A.det ≠ 0) : δ.mat A⁻¹ = -(A⁻¹ * δ.mat A * A⁻¹) := by
  have hu := isUnit_iff_ne_zero.mpr hA
  have h := congrArg (fun B => A⁻¹ * δ.mat B) (A.mul_nonsing_inv hu)
  dsimp only at h
  rw [mat_mul,mat_one,mul_add,mul_zero,← mul_assoc,nonsing_inv_mul_cancel_left _ _ hu] at h
  exact eq_neg_of_add_eq_zero_right h

structure MatrixFirst (F G : ℂ → Mat r) (t : ℂ) : Prop where
  smooth : DifferentiableAt ℂ F t
  variation : DifferentiableAt ℂ G t
  eval : IsAlgebraic ℚ t → δ.mat (F t) = G t
  derivative : IsAlgebraic ℚ t → δ.mat (deriv F t) = deriv G t

variable {δ} {P : Finset ℂ} {F G : ℂ → Mat r} {t : ℂ}

theorem deriv_entry (h : DifferentiableAt ℂ F t) (i j) :
    deriv (fun z => F z i j) t = deriv F t i j :=
  ((LogDegree.entry i j).hasFDerivAt.comp_hasDerivAt t h.hasDerivAt).deriv

theorem smooth_entries (h : ∀ i j, DifferentiableAt ℂ (fun z => F z i j) t) : DifferentiableAt ℂ F t := by
  let L : (Fin r × Fin r → ℂ) →ₗ[ℂ] Mat r :=
    { toFun := fun v i j => v (i,j), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hh : DifferentiableAt ℂ (fun z (i : Fin r × Fin r) => F z i.1 i.2) t :=
    differentiableAt_pi.mpr (fun i => h _ _)
  exact L.toContinuousLinearMap.differentiableAt.comp t hh

theorem matrix_first (h : ∀ i j, First δ (fun z => F z i j) (fun z => G z i j) t) : MatrixFirst δ F G t := by
  have hf := smooth_entries fun i j => (h i j).smooth
  have hg := smooth_entries fun i j => (h i j).variation
  refine ⟨hf,hg,fun ht => Matrix.ext fun i j => (h i j).eval ht,fun ht => Matrix.ext fun i j => ?_⟩
  exact (congrArg δ (deriv_entry hf i j).symm).trans (((h i j).derivative ht).trans (deriv_entry hg i j))

theorem first_regular (δ : ArithmeticDerivation) (h : Regular P F) :
    ∃ G, Regular P G ∧ ∀ t ∉ P, MatrixFirst δ F G t := by
  obtain ⟨N,q,hq⟩ := h
  let b := polePolynomial P ^ N
  have he (t) : b.eval t = poles P t ^ N := by simp only [b,Polynomial.eval_pow,eval_polePolynomial]
  choose u hu using fun i j => δ.exists_first_ratio (q i j) b
  let G : ℂ → Mat r := fun z i j => (u i j).eval z / (b.eval z)^2
  refine ⟨G,⟨N*2,u,fun z _ i j => by simp only [G,he,pow_mul]⟩,fun t ht => matrix_first fun i j => ?_⟩
  have hb : b.eval t ≠ 0 := by rw [he]; exact pow_ne_zero _ ((poles_ne_zero P t).mpr ht)
  apply (hu i j t hb).congr _ .rfl
  filter_upwards [P.finite_toSet.isClosed.isOpen_compl.eventually_mem ht] with z hz
  rw [hq _ hz,he]

theorem kills_equivariant (δ : ArithmeticDerivation) (h : Equivariant P F)
    (ht : t ∉ P) (ha : IsAlgebraic ℚ t) : δ.mat (F t) = 0 := by
  ext i j
  apply δ.kills
  apply algebraic_of_finite_orbit
  apply (Set.finite_singleton (F t i j)).subset
  rintro _ ⟨σ,rfl⟩
  have he := h σ t ht
  rw [σ.fix ha] at he
  exact congrArg (fun A : Mat r => A i j) he.symm

end
end ZilberPink.ArithmeticDerivation
