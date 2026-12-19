import ZilberPink.DirichletWeightedMixture
import ZilberPink.DirichletWeightedTransition
import ZilberPink.DirichletWeightedAdjoint

/-!
# Averaging four positive matrices at a fixed mesh size
-/

namespace ZilberPink.Energy.Dirichlet.Weighted

open Matrix Filter Set Hermitian Function
open scoped Topology ContDiff Matrix.Norms.Frobenius ComplexOrder
noncomputable section

variable {r : ℕ} {c : ℂ} {s : ℝ}

def Small (c : ℂ) (s : ℝ) : Prop := |s*c.re| < 1 ∧ |s*c.im| < 1

theorem small_near (c : ℂ) : ∀ᶠ s in 𝓝 (0:ℝ), Small c s := by
  have h (a : ℝ) : ∀ᶠ s in 𝓝 (0:ℝ), |s*a| < 1 :=
    ((continuous_id.mul_const a).abs.continuousAt (x := 0)).eventually (gt_mem_nhds (by simp))
  exact (h _).and (h _)

def combine {E : Type*} [AddCommGroup E] [Module ℝ E] (t : ℝ) (A B : E) :=
  ((1+t)/2) • A + ((1-t)/2) • B

def four {E : Type*} [AddCommGroup E] [Module ℝ E] (c : ℂ) (s : ℝ) (H : Fin 4 → E) :=
  combine 0 (combine (s*c.re) (H 0) (H 1)) (combine (-s*c.im) (H 2) (H 3))

def mean (c : ℂ) (s : ℝ) (H : Fin 4 → Mat r) :=
  combine 0 (four c s H) (four c s (fun i => (H i)⁻¹))⁻¹

theorem arithmetic_four (c : ℂ) (s : ℝ) (H : Point → Mat r) (t z : ℂ) :
    arithmetic c T H (s,t,z) = four c s (fun i => H (t+s • direction i,z)) := by
  rw [arithmetic_apply]
  change _ = combine _ (combine _ (H (t+s • (1:ℂ),z)) (H (t+s • (-1:ℂ),z)))
    (combine _ (H (t+s • Complex.I,z)) (H (t+s • (-Complex.I),z)))
  simp only [combine,smul_neg,← sub_eq_add_neg]
  module

theorem average_mean (c : ℂ) (s : ℝ) (H : Point → Mat r) (t z : ℂ) :
    average c T H (s,t,z) = mean c s (fun i => H (t+s • direction i,z)) := by
  simp only [average,mean,arithmetic_four,Pi.smul_apply,Pi.inv_apply,Pi.add_apply,combine,add_zero,sub_zero,smul_add]

theorem combine_pos {A B : Mat r} {t : ℝ} (h : |t| < 1) (ha : A.PosDef) (hb : B.PosDef) :
    (combine t A B).PosDef := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  exact (ha.smul (by linarith : 0 < (1+t)/2)).add (hb.smul (by linarith : 0 < (1-t)/2))

theorem four_pos {H : Fin 4 → Mat r} (h : Small c s) (hp : ∀ i, (H i).PosDef) : (four c s H).PosDef :=
  combine_pos (by simp) (combine_pos h.1 (hp 0) (hp 1))
    (combine_pos (by simpa only [neg_mul,abs_neg] using h.2) (hp 2) (hp 3))

theorem mean_pos {H : Fin 4 → Mat r} (h : Small c s) (hp : ∀ i, (H i).PosDef) : (mean c s H).PosDef :=
  combine_pos (by simp) (four_pos h hp) (four_pos h (fun i => (hp i).inv)).inv

theorem mean_same {A : Mat r} (h : A.PosDef) (c : ℂ) (s : ℝ) : mean c s (fun _ => A) = A := by
  have he (t : ℝ) (B : Mat r) : combine t B B = B := by unfold combine; module
  simp only [mean,four,he,nonsing_inv_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp h.isUnit)]

theorem mean_change {A B : Mat r} (hA : IsUnit A.det) (hB : IsUnit B.det) (H : Fin 4 → Mat r) (c : ℂ) (s : ℝ) :
    mean c s (fun i => A * H i * B) = A * mean c s H * B := by
  have he (L R : Mat r) (G : Fin 4 → Mat r) : four c s (fun i => L * G i * R) = L * four c s G * R := by
    simp only [four,combine,mul_smul_comm,smul_mul_assoc,mul_add,add_mul]
  have hv : (fun i => (A * H i * B)⁻¹) = fun i => B⁻¹ * (H i)⁻¹ * A⁻¹ := by
    funext i; simp only [Matrix.mul_inv_rev,mul_assoc]
  simp only [mean,hv,he]
  simp only [Matrix.mul_inv_rev,nonsing_inv_nonsing_inv _ hA,nonsing_inv_nonsing_inv _ hB,
    combine,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,mul_assoc]

variable {E : Type} [NormedAddCommGroup E]
    {x : E} {S : Set (E → Mat r)}

theorem Mixture.combine {A B : E → Mat r} {t : ℝ} (h : |t| < 1) (ha : Mixture S x A) (hb : Mixture S x B) :
    Mixture S x (fun y => Weighted.combine t (A y) (B y)) := by
  obtain ⟨h₁,h₂⟩ := abs_lt.mp h
  exact ha.blend hb (by linarith : 0 ≤ (1+t)/2) (by linarith : 0 ≤ (1-t)/2) (by ring)

theorem Mixture.four {H : Fin 4 → E → Mat r} (h : Small c s) (hp : ∀ i, Mixture S x (H i)) :
    Mixture S x (fun y => Weighted.four c s (fun i => H i y)) :=
  Mixture.combine (by simp) (Mixture.combine h.1 (hp 0) (hp 1))
    (Mixture.combine (by simpa only [neg_mul,abs_neg] using h.2) (hp 2) (hp 3))

theorem Mixture.mean {H : Fin 4 → E → Mat r} (h : Small c s) (hp : ∀ i, Mixture S x (H i)) :
    Mixture S x (fun y => Weighted.mean c s (fun i => H i y)) :=
  Mixture.combine (by simp) (Mixture.four h hp) (Mixture.four h (fun i => (hp i).inv)).inv

end
end ZilberPink.Energy.Dirichlet.Weighted
