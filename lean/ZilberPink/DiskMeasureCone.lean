import ZilberPink.DiskMomentsSupport

/-!
# Polynomial inequalities of rational and real degree
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction
noncomputable section

namespace MeasureConstruction

variable {n : ℕ} {f g : Vec n → ℝ} {d e : ℝ}

def Admits (d : ℝ) (f : Vec n → ℝ) : Prop :=
  ∃ (l m : ℕ) (p : ZPoly n), 0 < l ∧ 0 < m ∧ (l:ℝ) ≤ m*d ∧ p ≠ 0 ∧ p.totalDegree ≤ l ∧
    ∀ z, ‖MvPolynomial.eval z (cast n p)‖ ≤ Real.exp (l*(fs z/2)+m*f z)

theorem Admits.add (hf : Admits d f) (hg : Admits e g) : Admits (d+e) (fun z => f z+g z) := by
  obtain ⟨l,m,p,hl,hm,hd,hp,hd',hf⟩ := hf
  obtain ⟨k,r,q,hk,hr,he,hq,he',hg⟩ := hg
  refine ⟨r*l+m*k,r*m,p^r*q^m,by positivity,by positivity,?_,
    mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hq),product_degree hd' he' _ _,fun z => ?_⟩
  · push_cast
    linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) r),
      mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) m)]
  refine (product_norm (hf z) (hg z) _ _).trans_eq ?_
  push_cast
  congr 1
  ring

theorem Admits.scale (hf : Admits d f) {k r : ℕ} (hk : 0 < k) (hr : 0 < r)
    (h : k*d ≤ r*e) (h' : ∀ z, k*f z ≤ r*g z) : Admits e g := by
  obtain ⟨l,m,p,hl,hm,hd,hp,hd',hf⟩ := hf
  refine ⟨k*l,r*m,p^k,by positivity,by positivity,?_,pow_ne_zero _ hp,
    (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hd'),fun z => ?_⟩
  · push_cast
    linarith only [mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α:=ℝ) k),
      mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) m)]
  rw [map_pow,map_pow,norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) (hf z) k).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left (h' z) (Nat.cast_nonneg (α:=ℝ) m)]

theorem Admits.mono (h : Admits d f) (hd : d ≤ e) (hf : ∀ z, f z ≤ g z) : Admits e g :=
  h.scale (k:=1) (r:=1) (by omega) (by omega) (by simpa using hd) (fun z => by simpa using hf z)

def Cone (d : ℝ) (f : Vec n → ℝ) : Prop :=
  0 ≤ d ∧ ∀ ε : ℝ, 0 < ε → Admits (d+ε) (fun z => f z+ε)

theorem cone_poly {p : ZPoly n} (hp : p ≠ 0) {l : ℕ} (hl : p.totalDegree ≤ l)
    (h : ∀ z, ‖MvPolynomial.eval z (cast n p)‖ ≤ Real.exp (l*(fs z/2)+f z)) : Cone l f := by
  refine ⟨Nat.cast_nonneg _,fun ε he => ?_⟩
  obtain ⟨m,hm⟩ := exists_nat_gt (1/ε)
  have hm' : (1:ℝ) < m*ε := (div_lt_iff₀ he).mp hm
  have hm'' : 0 < m := Nat.cast_pos.mp ((one_div_pos.mpr he).trans hm)
  refine ⟨m*l+1,m,p^m,by omega,hm'',by push_cast; linarith,pow_ne_zero _ hp,
    (MvPolynomial.totalDegree_pow _ _).trans ((Nat.mul_le_mul_left _ hl).trans (Nat.le_succ _)),fun z => ?_⟩
  rw [map_pow,map_pow,norm_pow]
  refine (pow_le_pow_left₀ (norm_nonneg _) (h z) m).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  push_cast
  linarith [fs_nonneg z]

theorem cone_nonneg (hd : 0 ≤ d) (hf : ∀ z, 0 ≤ f z) : Cone d f := by
  have h := cone_poly (n:=n) (l:=0) (f:=f) one_ne_zero (by simp) (by simpa using hf)
  refine ⟨hd,fun ε he => (h.2 ε he).mono ?_ (fun _ => le_rfl)⟩
  simpa using hd

theorem Cone.add (h : Cone d f) (h' : Cone e g) : Cone (d+e) (fun z => f z+g z) := by
  refine ⟨add_nonneg h.1 h'.1,fun ε he => ?_⟩
  exact ((h.2 _ (half_pos he)).add (h'.2 _ (half_pos he))).mono (by linarith) (fun _ => by linarith)

end MeasureConstruction
end
end ZilberPink.Precision.DiskMoments
