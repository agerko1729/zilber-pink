import Mathlib.NumberTheory.Divisors
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith

/-!
# Weighted sums of arithmetic functions
-/

namespace ZilberPink.QuadraticSum

noncomputable section

def conv (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ n.divisorsAntidiagonal, f p.1 * g p.2

def W (f : ℕ → ℝ) (s x : ℝ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n * (n:ℝ)^(-s)

def Bounded (c : ℕ → ℝ) (q : ℝ) : Prop :=
  ∀ N : ℕ, |∑ n ∈ Finset.Icc 1 N, c n| ≤ q

end
end ZilberPink.QuadraticSum

/-!
# Dirichlet's hyperbola decomposition

A pair of positive integers of product at most a squared
cutoff has at least one coordinate at most the cutoff. The
overlap is precisely the full square of side the cutoff.
-/

namespace ZilberPink.QuadraticSum
open Finset
noncomputable section

def D (x : ℝ) : Finset ℕ := Icc 1 ⌊x⌋₊

theorem mem_D {x : ℝ} {n : ℕ} : n ∈ D x ↔ 0 < n ∧ (n:ℝ) ≤ x := by
  rw [D,mem_Icc]
  constructor
  · rintro ⟨hn,h⟩
    exact ⟨hn,(Nat.le_floor_iff' (by omega)).mp h⟩
  rintro ⟨hn,h⟩
  exact ⟨hn,Nat.le_floor h⟩

def term (f : ℕ → ℝ) (s : ℝ) (n : ℕ) : ℝ := f n * (n:ℝ)^(-s)

theorem weighted (f : ℕ → ℝ) (s x : ℝ) : W f s x = ∑ n ∈ D x, term f s n := rfl

private def area (x : ℝ) := (D x).biUnion Nat.divisorsAntidiagonal

private theorem mem_area {x : ℝ} {i j : ℕ} :
    (i,j) ∈ area x ↔ 0 < i ∧ 0 < j ∧ (i:ℝ)*j ≤ x := by
  simp only [area,mem_biUnion,Nat.mem_divisorsAntidiagonal,mem_D]
  constructor
  · rintro ⟨n,⟨hn,hd⟩,he,_⟩
    subst n
    exact ⟨Nat.pos_of_mul_pos_right hn,Nat.pos_of_mul_pos_left hn,by simpa using hd⟩
  rintro ⟨hi,hj,hd⟩
  exact ⟨i*j,⟨mul_pos hi hj,by simpa using hd⟩,rfl,(mul_pos hi hj).ne'⟩

private theorem sum_area (f g : ℕ → ℝ) (s x : ℝ) :
    W (conv f g) s x = ∑ p ∈ area x, term f s p.1 * term g s p.2 := by
  rw [weighted,area,sum_biUnion]
  · refine sum_congr rfl fun n _ => ?_
    rw [term,conv,sum_mul]
    refine sum_congr rfl fun p hp => ?_
    rw [←(Nat.mem_divisorsAntidiagonal.mp hp).1,Nat.cast_mul,Real.mul_rpow (by positivity) (by positivity)]
    unfold term
    ring
  intro i _ j _ hn
  apply disjoint_left.mpr
  intro p hp hq
  exact hn ((Nat.mem_divisorsAntidiagonal.mp hp).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hq).1)

private def arm (x a : ℝ) := (D a).biUnion fun (i : ℕ) => {i} ×ˢ D (x/i)
private def other (x a : ℝ) := (arm x a).image Prod.swap

private theorem mem_arm {x a : ℝ} {i j : ℕ} :
    (i,j) ∈ arm x a ↔ (i,j) ∈ area x ∧ (i:ℝ) ≤ a := by
  simp only [arm,mem_biUnion,mem_product,mem_singleton,mem_D,mem_area]
  constructor
  · rintro ⟨l,⟨hi,h⟩,rfl,hj,h'⟩
    exact ⟨⟨hi,hj,by rw [mul_comm];exact (le_div_iff₀ (Nat.cast_pos.mpr hi)).mp h'⟩,h⟩
  rintro ⟨⟨hi,hj,h⟩,h'⟩
  exact ⟨i,⟨hi,h'⟩,rfl,hj,(le_div_iff₀ (Nat.cast_pos.mpr hi)).mpr (by rwa [mul_comm])⟩

private theorem mem_other {x a : ℝ} {i j : ℕ} :
    (i,j) ∈ other x a ↔ (i,j) ∈ area x ∧ (j:ℝ) ≤ a := by
  have h : (i,j) ∈ other x a ↔ (j,i) ∈ arm x a := by
    change Prod.swap (j,i) ∈ (arm x a).image Prod.swap ↔ _
    simp only [mem_image,Prod.swap_injective.eq_iff,exists_eq_right]
  rw [h,mem_arm,mem_area,mem_area,mul_comm (j:ℝ)]
  tauto

private theorem sum_arm (f g : ℕ → ℝ) (s x a : ℝ) :
    (∑ p ∈ arm x a, term f s p.1 * term g s p.2) =
    ∑ i ∈ D a, term f s i * W g s (x/i) := by
  rw [arm,sum_biUnion]
  · refine sum_congr rfl fun i _ => ?_
    rw [weighted,mul_sum,sum_product,sum_singleton]
  intro i _ j _ hn
  apply disjoint_left.mpr
  intro p hp hq
  exact hn ((mem_singleton.mp (mem_product.mp hp).1).symm.trans (mem_singleton.mp (mem_product.mp hq).1))

private theorem squares {a : ℝ} (ha : 0 < a) :
    arm (a*a) a ∪ other (a*a) a = area (a*a) ∧
    arm (a*a) a ∩ other (a*a) a = D a ×ˢ D a := by
  constructor
  · ext ⟨i,j⟩
    rw [mem_union,mem_arm,mem_other,←and_or_left]
    refine and_iff_left_of_imp fun h => ?_
    by_contra! hh
    have hu := (mem_area.mp h).2.2
    nlinarith only [hu,hh.1,hh.2,ha,mul_pos (sub_pos.mpr hh.1) (sub_pos.mpr hh.2)]
  ext ⟨i,j⟩
  simp only [mem_inter,mem_arm,mem_other,mem_area,mem_product,mem_D]
  constructor
  · tauto
  rintro ⟨⟨hi,hl⟩,⟨hj,hr⟩⟩
  have hm := mul_le_mul hl hr (Nat.cast_nonneg _) ha.le
  exact ⟨⟨⟨hi,hj,hm⟩,hl⟩,⟨⟨hi,hj,hm⟩,hr⟩⟩

theorem hyperbola (f g : ℕ → ℝ) (s : ℝ) {a : ℝ} (ha : 0 < a) :
    W (conv f g) s (a*a) =
      (∑ i ∈ D a, term g s i * W f s (a*a/i)) +
      ∑ i ∈ D a, term f s i * (W g s (a*a/i) - W g s a) := by
  let M := fun p : ℕ × ℕ => term f s p.1 * term g s p.2
  obtain ⟨hu,hi⟩ := squares ha
  have hp : (∑ p ∈ other (a*a) a, M p) = ∑ i ∈ D a, term g s i * W f s (a*a/i) := by
    rw [other,sum_image (Prod.swap_injective.injOn),←sum_arm]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have hb : (∑ p ∈ D a ×ˢ D a, M p) = ∑ i ∈ D a, term f s i * W g s a := by
    rw [sum_product]
    refine sum_congr rfl fun i _ => ?_
    rw [weighted,mul_sum]
  have hv := sum_union_inter (s₁:=arm (a*a) a) (s₂:=other (a*a) a) (f:=M)
  rw [hu,hi,hb,hp] at hv
  unfold M at hv
  rw [sum_arm,←sum_area] at hv
  simp only [mul_sub,sum_sub_distrib]
  linarith only [hv]

def mass (f : ℕ → ℝ) (s x : ℝ) : ℝ := W (fun n => |f n|) s x

theorem term_abs (f : ℕ → ℝ) (s : ℝ) (n : ℕ) :
    term (fun m => |f m|) s n = |term f s n| := by
  simp only [term,abs_mul,abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)]

theorem mass_eq (f : ℕ → ℝ) (s x : ℝ) : mass f s x = ∑ n ∈ D x, |term f s n| := by
  simp only [mass,weighted,term_abs]

theorem abs_le_mass (f : ℕ → ℝ) (s x : ℝ) : |W f s x| ≤ mass f s x := by
  rw [weighted,mass_eq]
  exact abs_sum_le_sum_abs ..

theorem mass_nonneg (f : ℕ → ℝ) (s x : ℝ) : 0 ≤ mass f s x :=
  (abs_nonneg _).trans (abs_le_mass f s x)

theorem W_mono {f g : ℕ → ℝ} (h : ∀ n, 0 < n → f n ≤ g n) (s x : ℝ) :
    W f s x ≤ W g s x := by
  apply sum_le_sum
  exact fun n hn => mul_le_mul_of_nonneg_right (h n (mem_D.mp hn).1) (by positivity)

theorem conv_mass (f g : ℕ → ℝ) (s x : ℝ) :
    mass (conv f g) s x ≤ mass f s x * mass g s x := by
  let F := fun n => |f n|
  let G := fun n => |g n|
  have hu (n : ℕ) : |conv f g n| ≤ conv F G n := by
    simp only [conv,F,G,←abs_mul]
    exact abs_sum_le_sum_abs ..
  have hs : area x ⊆ D x ×ˢ D x := by
    rintro ⟨i,j⟩ h
    obtain ⟨hi,hj,he⟩ := mem_area.mp h
    rw [mem_product,mem_D,mem_D]
    have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
    have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
    exact ⟨⟨hi, (le_mul_of_one_le_right (Nat.cast_nonneg _) hj').trans he⟩,
      ⟨hj, (le_mul_of_one_le_left (Nat.cast_nonneg _) hi').trans he⟩⟩
  apply (W_mono (fun n _ => hu n) s x).trans
  rw [sum_area,mass_eq,mass_eq,sum_mul_sum]
  rw [←sum_product' (D x) (D x) (fun i j => |term f s i| * |term g s j|)]
  simp only [F,G,term_abs]
  exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)

end
end ZilberPink.QuadraticSum
