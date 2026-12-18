import Mathlib.Algebra.Group.Subgroup.Ker
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.DenseEmbedding

/-!
# Marked coefficients and depth (§2)

The algebraic part of Lemma 2.1(2) works for any finitely generated group of
ordinary words. The inputs over the dyadic integers are two representations
with rows, a common choice of normalized column expressions, and a nonzero
Gram determinant for the first system. The Hodge-theoretic construction of
these data and the profinite substitution action are outside this file.

The squaring calculation uses an explicit displacement bound, proved here
from rational Taylor certificates at finite precision. The orbit bound
counts reduced entries. Extension on a stabilizer is proved for abstract
groups from the change-of-basis identities. For Proposition 2.3 we prove
the algebraic reduction at one scale and the finite-orbit consequence
of unbounded precision on a fixed subgroup. The intervening return and
comparison estimates remain open here.
-/

namespace ZilberPink.Trace

open Matrix

noncomputable section

/-- Matrix representation and marked covector. A group homomorphism into the
matrix monoid automatically has invertible image. -/
structure Pointed (W D R : Type*) [Group W] [Fintype D] [DecidableEq D] [CommRing R] where
  P : W →* Matrix D D R
  row : D → R

section Coefficients

variable {W D H T R S : Type*} [Group W] [Fintype D] [DecidableEq D] [Fintype T]
  [CommRing R] [CommRing S]

/-- The marked coefficient at a word. The index `e` selects the distinguished column. -/
def coefficient (X : Pointed W D R) (e : D) (x : W) : R := (X.row ᵥ* X.P x) e

/-- Every basis column is a prescribed finite linear combination of translates
of the marked column. The common finite index `T` can include zero coefficients. -/
def Normalized (X : Pointed W D R) (e : D) (w : T → W) (b : D → T → R) : Prop :=
  ∀ j k, (∑ a, b j a • X.P (w a)) k e = (1 : Matrix D D R) k j

/-- The rows of the Gram matrix. `product_formula` at the identity identifies
its entries with the marked coefficients of products of basis expressions. -/
def gram (X : Pointed W D R) (w : T → W) (b : D → T → R) : Matrix D D R :=
  fun i => ∑ a, b i a • (X.row ᵥ* X.P (w a))

/-- A single finite list suffices for every second normalized system. -/
def tests [Fintype H] (u : H → W) (w : T → W) : Finset W := by
  classical
  exact Finset.univ.image w ∪ Finset.univ.image (fun p : T × Option H × T =>
    w p.1 * p.2.1.elim 1 u * w p.2.2)

theorem row_formula {X : Pointed W D R} {e : D} {w : T → W} {b : D → T → R}
    (hx : Normalized X e w b) (x : W) (j : D) :
    (X.row ᵥ* X.P x) j = ∑ a, b j a * coefficient X e (x * w a) := by
  let v := X.row ᵥ* X.P x
  have hv : (v ᵥ* (∑ a, b j a • X.P (w a))) e = v j := by
    calc
      _ = (v ᵥ* (1 : Matrix D D R)) j := by
        unfold Matrix.vecMul
        simp_rw [hx j]
      _ = v j := by rw [vecMul_one]
  change v j = _
  rw [← hv, vecMul_sum, Finset.sum_apply]
  simp only [vecMul_smul, Pi.smul_apply, smul_eq_mul, v, coefficient, vecMul_vecMul, map_mul]

theorem product_formula {X : Pointed W D R} {e : D} {w : T → W} {b : D → T → R}
    (hx : Normalized X e w b) (x : W) (i j : D) :
    (gram X w b * X.P x) i j =
      ∑ a, b i a * ∑ a', b j a' * coefficient X e (w a * x * w a') := by
  change ((∑ a, b i a • (X.row ᵥ* X.P (w a))) ᵥ* X.P x) j = _
  rw [sum_vecMul, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro a _
  rw [smul_vecMul, Pi.smul_apply, smul_eq_mul, vecMul_vecMul, ← map_mul, row_formula hx]

/-- Congruence of the tuple consisting only of the row and generator matrices. -/
def Agree (f : R →+* S) (u : H → W) (X Y : Pointed W D R) : Prop :=
  (∀ j, f (X.row j) = f (Y.row j)) ∧
    ∀ h, f.mapMatrix (X.P (u h)) = f.mapMatrix (Y.P (u h))

theorem all_words {f : R →+* S} {u : H → W} {X Y : Pointed W D R}
    (hu : Subgroup.closure (Set.range u) = ⊤) (ha : Agree f u X Y) (e : D) (x : W) :
    f (coefficient X e x) = f (coefficient Y e x) := by
  have hm : f.mapMatrix.toMonoidHom.comp X.P = f.mapMatrix.toMonoidHom.comp Y.P := by
    apply MonoidHom.eq_of_eqOn_dense hu
    rintro _ ⟨h, rfl⟩
    exact ha.2 h
  have hM : (X.P x).map f = (Y.P x).map f := DFunLike.congr_fun hm x
  have hr : f ∘ X.row = f ∘ Y.row := funext ha.1
  rw [coefficient, coefficient, RingHom.map_vecMul, RingHom.map_vecMul, hM, hr]

/-- Recover the row, Gram matrix and every Gram times generator product directly
from equal reduced coefficients on the prescribed finite list. -/
theorem recover [Fintype H] {f : R →+* S} {u : H → W} {X Y : Pointed W D R}
    {e : D} {w : T → W} {b : D → T → R} (hx : Normalized X e w b)
    (hy : Normalized Y e w b)
    (ht : ∀ x ∈ tests u w, f (coefficient X e x) = f (coefficient Y e x)) :
    (∀ j, f (X.row j) = f (Y.row j)) ∧
      f.mapMatrix (gram X w b) = f.mapMatrix (gram Y w b) ∧
      ∀ h, f.mapMatrix (gram X w b * X.P (u h)) = f.mapMatrix (gram Y w b * Y.P (u h)) := by
  classical
  have h₁ (a : T) : f (coefficient X e (w a)) = f (coefficient Y e (w a)) :=
    ht _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, rfl⟩))
  have h₂ (a : T) (o : Option H) (a' : T) :
      f (coefficient X e (w a * o.elim 1 u * w a')) =
        f (coefficient Y e (w a * o.elim 1 u * w a')) :=
    ht _ (Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨(a, o, a'), Finset.mem_univ _, rfl⟩))
  have hprod (o : Option H) :
      f.mapMatrix (gram X w b * X.P (o.elim 1 u)) =
        f.mapMatrix (gram Y w b * Y.P (o.elim 1 u)) := by
    ext i j
    change f ((gram X w b * X.P (o.elim 1 u)) i j) =
      f ((gram Y w b * Y.P (o.elim 1 u)) i j)
    simp only [product_formula hx, product_formula hy, map_sum, map_mul, h₂]
  refine ⟨?_, ?_, fun h => hprod (some h)⟩
  · intro j
    have hX := row_formula hx 1 j
    have hY := row_formula hy 1 j
    simp only [map_one, vecMul_one, one_mul] at hX hY
    simp only [hX, hY, map_sum, map_mul, h₁]
  · simpa using hprod none

end Coefficients

/-! ## Left multiplication in a word basis -/

section Regular

variable {W D T R A : Type*} [Group W] [Fintype D] [DecidableEq D] [Fintype T]
  [CommRing R] [Ring A] [Algebra R A]
  (ρ : W →* A) (B : Module.Basis D R A) (tr : A →ₗ[R] R)

/-- The regular representation on the span algebra, with the given trace
as its marked row. This trace can differ from the trace of left multiplication. -/
def regular : Pointed W D R where
  P := (Algebra.leftMulMatrix B).toMonoidHom.comp ρ
  row := fun i => tr (B i)

theorem regular_row (x : W) (j : D) :
    ((regular ρ B tr).row ᵥ* (regular ρ B tr).P x) j = tr (ρ x * B j) := by
  change (∑ i, tr (B i) * Algebra.leftMulMatrix B (ρ x) i j) = _
  have h := congrArg tr (B.sum_repr (ρ x * B j))
  simpa only [Algebra.leftMulMatrix_eq_repr_mul, map_sum, map_smul, smul_eq_mul, mul_comm]
    using h

theorem regular_coefficient {e : D} (he : B e = 1) (x : W) :
    coefficient (regular ρ B tr) e x = tr (ρ x) := by
  rw [coefficient, regular_row, he, mul_one]

variable {w : T → W} {b : D → T → R}

theorem regular_normalized {e : D} (he : B e = 1)
    (hb : ∀ j, ∑ a, b j a • ρ (w a) = B j) :
    Normalized (regular ρ B tr) e w b := by
  intro j i
  have h := congrArg (Algebra.leftMulMatrix B) (hb j)
  simp only [map_sum, map_smul] at h
  change (∑ a, b j a • Algebra.leftMulMatrix B (ρ (w a))) i e = _
  rw [h, Algebra.leftMulMatrix_eq_repr_mul, he, mul_one]
  simp [Finsupp.single_apply, Matrix.one_apply, eq_comm]

theorem regular_gram (hb : ∀ j, ∑ a, b j a • ρ (w a) = B j) (i j : D) :
    gram (regular ρ B tr) w b i j = tr (B i * B j) := by
  simp only [gram, Finset.sum_apply, Pi.smul_apply, regular_row, ← hb i, Finset.sum_mul,
    smul_mul_assoc, map_sum, map_smul]

/-- Nondegeneracy of the trace pairing gives a nonzero Gram determinant even
over an integral domain, without assuming that the determinant is a unit. -/
theorem regular_det_ne_zero [IsDomain R] (hb : ∀ j, ∑ a, b j a • ρ (w a) = B j)
    (htr : ∀ x : A, (∀ y, tr (x * y) = 0) → x = 0) :
    (gram (regular ρ B tr) w b).det ≠ 0 := by
  intro he
  obtain ⟨v, hv, hz⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr he
  let x := ∑ i, v i • B i
  have hz' (j : D) : tr (x * B j) = 0 := by
    simpa only [x, Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul,
      vecMul, dotProduct, regular_gram ρ B tr hb, Pi.zero_apply] using congrFun hz j
  have hx : x = 0 := by
    apply htr
    intro y
    rw [← B.sum_repr y]
    simp only [Finset.mul_sum, mul_smul_comm, map_sum, map_smul, hz', smul_zero,
      Finset.sum_const_zero]
  apply hv
  apply B.equivFun.symm.injective
  rw [map_zero, B.equivFun_symm_apply]
  exact hx

end Regular

/-! ## Changes of basis and stabilizers -/

section Extension

variable {W D T R Γ : Type*} [Group W] [Group Γ] [Fintype D] [DecidableEq D]
  [Fintype T] [CommRing R]

/-- A matrix fixes the marked column. -/
def FixesColumn (e : D) (A : Matrix D D R) : Prop :=
  ∀ i, A i e = (1 : Matrix D D R) i e

theorem vecMul_marked {e : D} {A : Matrix D D R} (h : FixesColumn e A) (v : D → R) :
    (v ᵥ* A) e = v e := by
  calc
    _ = (v ᵥ* (1 : Matrix D D R)) e := by
      unfold vecMul
      exact congrArg (dotProduct v) (funext h)
    _ = _ := by rw [vecMul_one]

theorem mul_marked {e : D} {A : Matrix D D R} (h : FixesColumn e A) (B : Matrix D D R)
    (i : D) : (B * A) i e = B i e := vecMul_marked h (B i)

/-- The substituted representation in the new basis, with the same
change of basis applied to the marked row. -/
def rebase (X : Pointed W D R) (α : W →* W) (C : (Matrix D D R)ˣ) : Pointed W D R where
  P :=
    { toFun := fun a => (↑C⁻¹ : Matrix D D R) * X.P (α a) * ↑C
      map_one' := by simp
      map_mul' := by intros; simp [mul_assoc] }
  row := X.row ᵥ* ↑C

theorem coefficient_rebase (X : Pointed W D R) (α : W →* W) (C : (Matrix D D R)ˣ)
    {e : D} (hc : FixesColumn e (C : Matrix D D R)) (a : W) :
    coefficient (rebase X α C) e a = coefficient X e (α a) := by
  change ((X.row ᵥ* (C : Matrix D D R)) ᵥ*
    ((↑C⁻¹ : Matrix D D R) * X.P (α a) * (C : Matrix D D R))) e = _
  rw [vecMul_vecMul, ← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul,
    ← vecMul_vecMul, vecMul_marked hc]
  rfl

/-- A matrix that intertwines substitution and fixes the marked column
is uniquely determined by the basis word expressions. -/
theorem intertwiner_formula {X : Pointed W D R} {e : D} {w : T → W} {b : D → T → R}
    (hx : Normalized X e w b) {α : W → W} {C : Matrix D D R}
    (hc : FixesColumn e C) (hi : ∀ a, C * X.P a = X.P (α a) * C) (i j : D) :
    C i j = (∑ a, b j a • X.P (α (w a))) i e := by
  have h : C * (∑ a, b j a • X.P (w a)) = (∑ a, b j a • X.P (α (w a))) * C := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, hi]
  have he : (C * (∑ a, b j a • X.P (w a))) i e =
      ((∑ a, b j a • X.P (α (w a))) * C) i e := congrArg (fun A => A i e) h
  rw [mul_marked hc] at he
  rw [← he]
  calc
    _ = (C * (1 : Matrix D D R)) i j := by rw [mul_one]
    _ = _ := by simp only [Matrix.mul_apply, hx j]

theorem normalized_rebase (X : Pointed W D R) (α : W →* W) (C : (Matrix D D R)ˣ)
    {e : D} {w : T → W} {b : D → T → R} (hc : FixesColumn e (C : Matrix D D R))
    (hb : ∀ i j, (C : Matrix D D R) i j = (∑ a, b j a • X.P (α (w a))) i e) :
    Normalized (rebase X α C) e w b := by
  intro j i
  change (∑ a, b j a • ((↑C⁻¹ : Matrix D D R) * X.P (α (w a)) * (C : Matrix D D R))) i e = _
  have he : (∑ a, b j a • ((↑C⁻¹ : Matrix D D R) * X.P (α (w a)) * (C : Matrix D D R))) =
      (↑C⁻¹ : Matrix D D R) * (∑ a, b j a • X.P (α (w a))) * (C : Matrix D D R) := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  rw [he, mul_marked hc, ← Units.inv_mul C]
  simp only [Matrix.mul_apply, hb]

/-- The algebraic extension in Lemma 2.1(3). Here `C g` is the change
of basis for the substitution by `α g` (i.e. the paper's `C_{g⁻¹}`).
Geometric descent and continuity of the action are separate issues. -/
theorem stabilizer_extension {X : Pointed W D R} {e : D} {w : T → W} {b : D → T → R}
    (hx : Normalized X e w b) (α : Γ →* MulAut W) (C : Γ → (Matrix D D R)ˣ)
    (hc : ∀ g, FixesColumn e (C g : Matrix D D R))
    (hst : ∀ g, rebase X (α g).toMonoidHom (C g) = X) :
    ∃ P : SemidirectProduct W Γ α →* Matrix D D R,
      (∀ a, P (SemidirectProduct.inl a) = X.P a) ∧
      (∀ g, P (SemidirectProduct.inr g) = ↑(C g) ∧
        FixesColumn e (P (SemidirectProduct.inr g)) ∧
        X.row ᵥ* P (SemidirectProduct.inr g) = X.row) := by
  let M (g : Γ) : Matrix D D R := C g
  have hi (g : Γ) (a : W) : M g * X.P a = X.P (α g a) * M g := by
    have he := congrArg (fun Y => Y.P a) (hst g)
    change (↑(C g)⁻¹ : Matrix D D R) * X.P (α g a) * (C g : Matrix D D R) = X.P a at he
    rw [← he]
    simp [M, ← mul_assoc]
  have hunique (g : Γ) (A : Matrix D D R) (ha : FixesColumn e A)
      (ht : ∀ a, A * X.P a = X.P (α g a) * A) : M g = A := by
    ext i j
    exact (intertwiner_formula hx (hc g) (hi g) i j).trans
      (intertwiner_formula hx ha ht i j).symm
  have hm₁ : M 1 = 1 := hunique _ _ (fun _ => rfl) (by simp)
  have hm (g k : Γ) : M (g * k) = M g * M k := by
    apply hunique
    · exact fun i => (mul_marked (hc k) (M g) i).trans (hc g i)
    · intro a
      rw [mul_assoc, hi, ← mul_assoc, hi, mul_assoc, map_mul]
      rfl
  let P : SemidirectProduct W Γ α →* Matrix D D R :=
    { toFun := fun x => X.P x.left * M x.right
      map_one' := by simp [hm₁]
      map_mul' := by
        intro x y
        rw [SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul, hm]
        simp only [mul_assoc]
        rw [← mul_assoc (M x.right), hi, mul_assoc] }
  refine ⟨P, ?_, ?_⟩
  · intro a
    change X.P a * M 1 = _
    rw [hm₁, mul_one]
  · intro g
    have he : P (SemidirectProduct.inr g) = ↑(C g) := by
      change X.P 1 * M g = _
      rw [map_one, one_mul]
    rw [he]
    exact ⟨rfl, hc g, congrArg Pointed.row (hst g)⟩

end Extension

section Dyadic

variable {W D H T : Type*} [Group W] [Fintype D] [DecidableEq D] [Fintype H] [Fintype T]

/-- Reduction modulo `2^n` of an actual dyadic integer. -/
abbrev red (n : ℕ) : ℤ_[2] →+* ZMod (2 ^ n) := PadicInt.toZModPow n

/-- The nonzero hypothesis is essential since Mathlib's natural-valued
`valuation` assigns zero to zero. Congruence itself includes the zero case. -/
theorem precision_iff {x y : ℤ_[2]} (hxy : x ≠ y) (n : ℕ) :
    red n x = red n y ↔ n ≤ (x - y).valuation := by
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, red, PadicInt.ker_toZModPow,
    PadicInt.mem_span_pow_iff_le_valuation _ (sub_ne_zero.mpr hxy)]

theorem lower_precision {x y : ℤ_[2]} {m n : ℕ} (hmn : m ≤ n) (h : red n x = red n y) :
    red m x = red m y := by
  by_cases hxy : x = y
  · rw [hxy]
  · exact (precision_iff hxy m).mpr (hmn.trans ((precision_iff hxy n).mp h))

theorem cancel_loss {d x y : ℤ_[2]} (hd : d ≠ 0) (m : ℕ)
    (h : red (m + d.valuation) (d * x) = red (m + d.valuation) (d * y)) :
    red m x = red m y := by
  by_cases hxy : x = y
  · rw [hxy]
  · have hne : d * x ≠ d * y := fun he => hxy (mul_left_cancel₀ hd he)
    have hv := (precision_iff hne _).mp h
    rw [← mul_sub, PadicInt.valuation_mul hd (sub_ne_zero.mpr hxy)] at hv
    exact (precision_iff hxy m).mpr (by omega)

/-- The adjugate of the *original* Gram matrix suffices. The two Gram
matrices may differ, and neither is required to be invertible modulo two. -/
theorem gram_loss (G K P Q : Matrix D D ℤ_[2]) (hd : G.det ≠ 0) (m : ℕ)
    (hg : (red (m + G.det.valuation)).mapMatrix G = (red (m + G.det.valuation)).mapMatrix K)
    (hp : (red (m + G.det.valuation)).mapMatrix (G * P) =
      (red (m + G.det.valuation)).mapMatrix (K * Q)) :
    (red m).mapMatrix P = (red m).mapMatrix Q := by
  let f := red (m + G.det.valuation)
  have hh : f.mapMatrix (G * P) = f.mapMatrix (G * Q) := by
    rw [hp, map_mul, map_mul, hg]
  have ha := congrArg (fun A => f.mapMatrix G.adjugate * A) hh
  simp only [← map_mul, ← mul_assoc, adjugate_mul, smul_mul_assoc, one_mul] at ha
  ext i j
  exact cancel_loss hd m (congrArg (fun A => A i j) ha)

theorem tuple_of_tests {u : H → W} {X Y : Pointed W D ℤ_[2]}
    {e : D} {w : T → W} {b : D → T → ℤ_[2]} (hx : Normalized X e w b)
    (hy : Normalized Y e w b) (hd : (gram X w b).det ≠ 0) (m : ℕ)
    (ht : ∀ x ∈ tests u w, red (m + (gram X w b).det.valuation) (coefficient X e x) =
      red (m + (gram X w b).det.valuation) (coefficient Y e x)) :
    Agree (red m) u X Y := by
  obtain ⟨hr, hg, hp⟩ := recover hx hy ht
  exact ⟨fun j => lower_precision (Nat.le_add_right _ _) (hr j),
    fun h => gram_loss _ _ _ _ hd m hg (hp h)⟩

/-- Lemma 2.1(2) for normalized pointed systems. The tuple has exact depth
`n` when it agrees at precision `n` and disagrees at precision `n+1`.
The witness and its valuation are obtained from ordinary words, with a list
and a loss independent of `Y` and `n`. -/
theorem first_discrepancy {u : H → W} (hu : Subgroup.closure (Set.range u) = ⊤)
    {X Y : Pointed W D ℤ_[2]} {e : D} {w : T → W} {b : D → T → ℤ_[2]}
    (hx : Normalized X e w b) (hy : Normalized Y e w b) (hd : (gram X w b).det ≠ 0)
    {n : ℕ} (ha : Agree (red n) u X Y) (hn : ¬ Agree (red (n + 1)) u X Y) :
    (∀ x, red n (coefficient X e x) = red n (coefficient Y e x)) ∧
      ∃ x ∈ tests u w, coefficient Y e x ≠ coefficient X e x ∧
        n ≤ (coefficient Y e x - coefficient X e x).valuation ∧
        (coefficient Y e x - coefficient X e x).valuation ≤ n + (gram X w b).det.valuation := by
  have hall := all_words hu ha e
  refine ⟨hall, ?_⟩
  have hh : ¬ ∀ x ∈ tests u w,
      red (n + 1 + (gram X w b).det.valuation) (coefficient X e x) =
      red (n + 1 + (gram X w b).det.valuation) (coefficient Y e x) :=
    fun ht => hn (tuple_of_tests hx hy hd (n + 1) ht)
  push Not at hh
  obtain ⟨x, ht, hne⟩ := hh
  have hxy : coefficient Y e x ≠ coefficient X e x := fun he => hne (congrArg _ he.symm)
  refine ⟨x, ht, hxy, (precision_iff hxy n).mp (hall x).symm, ?_⟩
  have hlt := (precision_iff hxy _).not.mp (Ne.symm hne)
  omega

/-- The scalar difference at any positive precision is represented by
`2^t` times an odd integer, as used in the differing-digit experiment. -/
theorem odd_difference {x y : ℤ_[2]} (hxy : x ≠ y) {t M : ℕ}
    (ht : (x - y).valuation = t) (hM : 0 < M) :
    ∃ u : ℤ, Odd u ∧ red M x = red M y + 2 ^ t * (u : ZMod (2 ^ M)) := by
  let a := PadicInt.unitCoeff (sub_ne_zero.mpr hxy)
  let k := (red M (a : ℤ_[2])).val
  have hk : (k : ZMod (2 ^ M)) = red M (a : ℤ_[2]) := ZMod.natCast_zmod_val _
  have hu : IsUnit (k : ZMod (2 ^ M)) := by rw [hk]; exact a.isUnit.map (red M)
  have hodd := (ZMod.isUnit_natCast_iff_not_dvd_pow Nat.prime_two hM).mp hu
  refine ⟨k, ⟨(k / 2 : ℕ), by omega⟩, ?_⟩
  have he : x - y = (a : ℤ_[2]) * (2 : ℤ_[2]) ^ t := by
    simpa only [ht, Nat.cast_ofNat] using PadicInt.unitCoeff_spec (sub_ne_zero.mpr hxy)
  rw [Int.cast_natCast, hk, ← sub_eq_iff_eq_add', ← map_sub, he, map_mul, map_pow, map_ofNat,
    mul_comm]

end Dyadic

/-! ## Precision of a tuple and the effect of squaring -/

section Depth

variable {J Z Γ : Type*}

/-- Entrywise reduction. Equality at precision `n` means agreement of all
the first `n` digits. -/
def digits (n : ℕ) (v : J → ℤ_[2]) : J → ZMod (2 ^ n) := fun i => red n (v i)

/-- This definition needs no convention for the valuation of zero. -/
def ExactDepth (n : ℕ) (v w : J → ℤ_[2]) : Prop :=
  digits n v = digits n w ∧ digits (n + 1) v ≠ digits (n + 1) w

theorem digits_mono {m n : ℕ} (hmn : m ≤ n) {v w : J → ℤ_[2]}
    (h : digits n v = digits n w) : digits m v = digits m w :=
  funext fun i => lower_precision hmn (congrFun h i)

theorem exists_depth {v w : J → ℤ_[2]} (hne : v ≠ w) : ∃ n, ExactDepth n v w := by
  classical
  have hex : ∃ n, digits n v ≠ digits n w := by
    by_contra! hall
    exact hne (funext fun i => PadicInt.ext_of_toZModPow.mp (fun n => congrFun (hall n) i))
  have hp := Nat.find_spec hex
  cases h : Nat.find hex with
  | zero =>
    rw [h] at hp
    exact (hp (funext fun _ => (Subsingleton.elim _ _ : (_ : ZMod 1) = _))).elim
  | succ n =>
    exact ⟨n, not_not.mp (Nat.find_min hex (by omega)), h ▸ hp⟩

theorem exact_depth_ge {v w : J → ℤ_[2]} {m n : ℕ}
    (hd : ExactDepth n v w) (hm : digits m v = digits m w) : m ≤ n := by
  by_contra! hh
  exact hd.2 (digits_mono hh hm)

theorem double_precision (a : ℤ_[2]) (k : ℕ) :
    red (k + 1) (2 * a) = 0 ↔ red k a = 0 := by
  by_cases ha : a = 0
  · simp [ha]
  · have h₂ : (2 : ℤ_[2]) ≠ 0 := two_ne_zero
    have hval : (2 : ℤ_[2]).valuation = 1 := PadicInt.valuation_p
    have h₁ := precision_iff (mul_ne_zero h₂ ha) (k + 1)
    have h₀ := precision_iff ha k
    simp only [map_zero, sub_zero, PadicInt.valuation_mul h₂ ha, hval] at h₁ h₀
    rw [h₁, h₀]
    omega

/-- The extra two digits in the local Taylor estimate of Lemma 2.1(1).
It concerns the displacement of a map on the normalized locus. -/
def DisplacementBound (v : Z → J → ℤ_[2]) (f : Z → Z) : Prop :=
  ∀ n ≥ 2, ∀ x y, digits n (v x) = digits n (v y) →
    digits (n + 2) (v (f x) - v x) = digits (n + 2) (v (f y) - v y)

theorem red_zero_iff (n : ℕ) (a : ℤ_[2]) : red n a = 0 ↔ (2 : ℤ_[2]) ^ n ∣ a := by
  rw [← RingHom.mem_ker, red, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  rfl

/-- Taylor expansion along an integral line. At step size `2^n` both
the linear and quadratic error terms vanish modulo `2^(n+2)`. -/
theorem polynomial_step (p : Polynomial ℤ_[2]) {n : ℕ} (hn : 2 ≤ n)
    (hder : red 2 (p.derivative.eval 0) = 0) :
    red (n + 2) (p.eval (2 ^ n)) = red (n + 2) (p.eval 0) := by
  obtain ⟨c, hc⟩ := Polynomial.exists_mul_sq_add_linear_part_eq_eval_add p 0 (2 ^ n)
  rw [zero_add] at hc
  have hsq : red (n + 2) (((2 : ℤ_[2]) ^ n) ^ 2) = 0 := by
    rw [red_zero_iff, ← pow_mul]
    exact pow_dvd_pow _ (by omega)
  have hlin : red (n + 2) (p.derivative.eval 0 * 2 ^ n) = 0 := by
    rw [red_zero_iff, pow_add, mul_comm (p.derivative.eval 0)]
    exact mul_dvd_mul_left _ ((red_zero_iff _ _).mp hder)
  rw [← hc, map_add, map_add, map_mul, hsq, hlin, mul_zero, zero_add, zero_add]

/-- A finite-precision certificate for a rational function on a line.
Its endpoint values represent `a` and `b`, the denominator is a unit
at both endpoints and the numerator of the quotient derivative vanishes
modulo four at zero. The polynomials may depend on the precision. -/
def RationalStep (n : ℕ) (a b : ℤ_[2]) : Prop :=
  ∃ p q : Polynomial ℤ_[2], IsUnit (q.eval 0) ∧ IsUnit (q.eval (2 ^ n)) ∧
    red (n + 2) (a * q.eval 0) = red (n + 2) (p.eval 0) ∧
    red (n + 2) (b * q.eval (2 ^ n)) = red (n + 2) (p.eval (2 ^ n)) ∧
    red 2 (p.derivative.eval 0 * q.eval 0) = red 2 (q.derivative.eval 0 * p.eval 0)

theorem rational_step {a b : ℤ_[2]} {n : ℕ} (hn : 2 ≤ n) (hs : RationalStep n a b) :
    red (n + 2) a = red (n + 2) b := by
  obtain ⟨p, q, hq₀, hq₁, ha, hb, hd⟩ := hs
  let r := p * Polynomial.C (q.eval 0) - q * Polynomial.C (p.eval 0)
  have hder : red 2 (r.derivative.eval 0) = 0 := by
    simp only [r, Polynomial.derivative_mul,
      Polynomial.derivative_C, mul_zero, add_zero, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_C, map_sub, hd, sub_self]
  have h := polynomial_step r hn hder
  simp only [r, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C] at h
  rw [mul_comm (p.eval 0) (q.eval 0), sub_self, map_zero, map_sub, sub_eq_zero,
    map_mul, map_mul, ← hb, ← ha, map_mul, map_mul] at h
  apply ((hq₀.mul hq₁).map (red (n + 2))).mul_right_cancel
  rw [map_mul]
  simpa only [mul_assoc, mul_left_comm, mul_comm] using h.symm

/-- Reduction of the displacement bound to the one-variable certificates.
Obtaining such representatives for profinite substitutions remains an input. -/
theorem displacement_of_rational {v : Z → J → ℤ_[2]} {f : Z → Z}
    (h : ∀ n ≥ 2, ∀ x y, digits n (v x) = digits n (v y) → ∀ i,
      RationalStep n (v (f x) i - v x i) (v (f y) i - v y i)) :
    DisplacementBound v f := by
  intro n hn x y hxy
  exact funext fun i => rational_step hn (h n hn x y hxy i)

theorem depth_square {v : Z → J → ℤ_[2]} {f : Z → Z}
    (hb : DisplacementBound v f) {x : Z} {n : ℕ} (hn : 2 ≤ n)
    (hd : ExactDepth n (v (f x)) (v x)) : ExactDepth (n + 1) (v (f (f x))) (v x) := by
  have h := hb n hn (f x) x hd.1
  have hdbl : digits (n + 2) (v (f (f x)) - v x) =
      digits (n + 2) (fun i => 2 * (v (f x) i - v x i)) := by
    funext i
    have hi := congrFun h i
    simp only [digits, Pi.sub_apply] at hi ⊢
    calc
      _ = red (n + 2) (v (f (f x)) i - v (f x) i) +
          red (n + 2) (v (f x) i - v x i) := by rw [← map_add, sub_add_sub_cancel]
      _ = _ := by rw [hi, two_mul, map_add]
  have step (k : ℕ) (hk : k ≤ n + 1) :
      digits (k + 1) (v (f (f x))) = digits (k + 1) (v x) ↔
        digits k (v (f x)) = digits k (v x) := by
    have hk' := digits_mono (Nat.succ_le_succ hk) hdbl
    simp only [funext_iff, digits]
    apply forall_congr'
    intro i
    have hi := congrFun hk' i
    simp only [digits, Pi.sub_apply] at hi
    rw [← sub_eq_zero, ← map_sub, hi, double_precision, map_sub, sub_eq_zero]
  exact ⟨(step n (by omega)).mpr hd.1, (step (n + 1) le_rfl).not.mpr hd.2⟩

/-- Exact growth under repeated squaring for a group action with the indicated
Taylor estimate and initial agreement modulo four. -/
theorem depth_powers [Group Γ] [MulAction Γ Z] {v : Z → J → ℤ_[2]}
    (hb : ∀ g : Γ, DisplacementBound v (g • ·)) {x : Z} {g : Γ} {n : ℕ}
    (h₄ : digits 2 (v (g • x)) = digits 2 (v x))
    (hd : ExactDepth n (v (g • x)) (v x)) :
    2 ≤ n ∧ ∀ j : ℕ, ExactDepth (n + j) (v (g ^ (2 ^ j) • x)) (v x) := by
  have hn := exact_depth_ge hd h₄
  refine ⟨hn, ?_⟩
  intro j
  induction j with
  | zero => simpa using hd
  | succ j ih =>
    rw [pow_succ, pow_mul, pow_two, mul_smul]
    exact depth_square (hb (g ^ (2 ^ j))) (hn.trans (Nat.le_add_right n j)) ih

end Depth

/-! ## Counting tuples over a fixed residue class -/

section Counting

variable {J Z W D H : Type*} [Group W] [Fintype D] [DecidableEq D]

/-- The row contributes `d` entries and each generator contributes `d²`. -/
abbrev Entries (H D : Type*) := D ⊕ (H × D × D)

def entries (u : H → W) (X : Pointed W D ℤ_[2]) : Entries H D → ℤ_[2]
  | .inl j => X.row j
  | .inr (h, i, j) => X.P (u h) i j

theorem agree_iff {u : H → W} {X Y : Pointed W D ℤ_[2]} {n : ℕ} :
    Agree (red n) u X Y ↔ digits n (entries u X) = digits n (entries u Y) := by
  constructor
  · intro h
    funext a
    rcases a with j | ⟨h', i, j⟩
    · exact h.1 j
    · exact congrArg (fun A => A i j) (h.2 h')
  · intro h
    refine ⟨fun j => congrFun h (.inl j), fun h' => ?_⟩
    ext i j
    exact congrFun h (.inr (h', i, j))

/-- Low digits of the canonical representative at a higher precision. -/
theorem low_digits {n M : ℕ} (hn : n ≤ M) (a : ℤ_[2]) :
    (red M a).val % 2 ^ n = (red n a).val := by
  rw [← ZMod.val_natCast, ZMod.natCast_val, PadicInt.cast_toZModPow n M hn]

/-- Any family in the same residue class has at most this many distinct
reductions. The index of the family need not be finite. -/
theorem count_in_class [Fintype J] {v : Z → J → ℤ_[2]} {center : J → ℤ_[2]}
    {n M : ℕ} (hn : n ≤ M) (hc : ∀ z, digits n (v z) = digits n center) :
    Nat.card (Set.range (fun z => digits M (v z))) ≤ 2 ^ (Fintype.card J * (M - n)) := by
  classical
  let high (a : ZMod (2 ^ M)) : Fin (2 ^ (M - n)) :=
    ⟨a.val / 2 ^ n, by
      apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      rw [← pow_add, Nat.sub_add_cancel hn]
      exact a.val_lt⟩
  let encode : Set.range (fun z => digits M (v z)) → (J → Fin (2 ^ (M - n))) :=
    fun t i => high (t.val i)
  have hinj : Function.Injective encode := by
    rintro ⟨_, z, rfl⟩ ⟨_, z', rfl⟩ h
    apply Subtype.ext
    funext i
    have hdiv : (red M (v z i)).val / 2 ^ n = (red M (v z' i)).val / 2 ^ n :=
      congrArg Fin.val (congrFun h i)
    have hmod : (red M (v z i)).val % 2 ^ n = (red M (v z' i)).val % 2 ^ n := by
      rw [low_digits hn, low_digits hn]
      exact congrArg ZMod.val (congrFun ((hc z).trans (hc z').symm) i)
    apply ZMod.val_injective
    change (red M (v z i)).val = (red M (v z' i)).val
    rw [← Nat.mod_add_div (red M (v z i)).val (2 ^ n), hmod, hdiv, Nat.mod_add_div]
  calc
    _ ≤ Nat.card (J → Fin (2 ^ (M - n))) := Nat.card_le_card_of_injective encode hinj
    _ = _ := by rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ← pow_mul,
                     Nat.mul_comm]

/-- The entry-count bound of Lemma 2.1(3), applied to any indexed collection
of translates of a tuple. This is a bound on the reduced tuple orbit. -/
theorem tuple_orbit_bound [Fintype H] {u : H → W} {X : Pointed W D ℤ_[2]}
    {Y : Z → Pointed W D ℤ_[2]} {n M : ℕ} (hn : n ≤ M)
    (hc : ∀ z, Agree (red n) u (Y z) X) :
    Nat.card (Set.range (fun z => digits M (entries u (Y z)))) ≤
      2 ^ ((Fintype.card H * Fintype.card D ^ 2 + Fintype.card D) * (M - n)) := by
  have he := count_in_class hn (fun z => agree_iff.mp (hc z))
  simpa only [Entries, Fintype.card_sum, Fintype.card_prod, pow_two, Nat.add_comm] using he

end Counting

/-! ## The minimum-depth step of Proposition 2.3 -/

section Returns

variable {W D H T Z Γ J : Type*} [Group W] [Fintype D] [DecidableEq D] [Fintype H] [Fintype T]
  [Group Γ] [MulAction Γ Z]

theorem minimum_depth {A : Type*} {v : A → J → ℤ_[2]} {center : J → ℤ_[2]} {q : ℕ}
    (hbad : ∃ a, digits q (v a) ≠ digits q center) :
    ∃ n < q, (∀ a, digits n (v a) = digits n center) ∧
      ∃ a, ExactDepth n (v a) center := by
  classical
  obtain ⟨a, ha⟩ := hbad
  obtain ⟨m, hm⟩ := exists_depth (fun he => ha (congrArg (digits q) he))
  have hmq : m < q := lt_of_not_ge fun h => ha (digits_mono h hm.1)
  have hex : ∃ n, ∃ a, ExactDepth n (v a) center := ⟨m, a, hm⟩
  refine ⟨Nat.find hex, lt_of_le_of_lt (Nat.find_min' hex ⟨a, hm⟩) hmq, ?_,
    Nat.find_spec hex⟩
  intro a'
  by_cases he : v a' = center
  · rw [he]
  · obtain ⟨n, hn⟩ := exists_depth he
    exact digits_mono (Nat.find_min' hex ⟨a', hn⟩) hn.1

/-- The single-scale algebraic reduction of Proposition 2.3. From failure
at a target precision `q` obtain an element at the raised depth, an ordinary
test word with a first discrepancy at `t`, and a bound on the number of
distinct markings at `t+s` independent of the initial depth. No return,
packet, entropy or comparison estimate is included. -/
theorem discrepancy_and_orbit_bound {u : H → W} (hu : Subgroup.closure (Set.range u) = ⊤)
    {X : Z → Pointed W D ℤ_[2]} {z : Z} {e : D} {w : T → W} {b : D → T → ℤ_[2]}
    (hnorm : ∀ g : Γ, Normalized (X (g • z)) e w b)
    (hd : (gram (X z) w b).det ≠ 0)
    (h₄ : ∀ g : Γ, Agree (red 2) u (X (g • z)) (X z))
    (hb : ∀ g : Γ, DisplacementBound (fun y => entries u (X y)) (g • ·))
    (s q : ℕ) (hbad : ∃ g : Γ, ¬ Agree (red q) u (X (g • z)) (X z)) :
    let c := (gram (X z) w b).det.valuation
    let L := Fintype.card H * Fintype.card D ^ 2 + Fintype.card D
    ∃ n < q, 2 ≤ n ∧ (∀ g : Γ, Agree (red n) u (X (g • z)) (X z)) ∧
      ∃ g' : Γ, ExactDepth (max s n) (entries u (X (g' • z))) (entries u (X z)) ∧
      ∃ a ∈ tests u w, ∃ t, max s n ≤ t ∧ t ≤ max s n + c ∧
        coefficient (X (g' • z)) e a ≠ coefficient (X z) e a ∧
        (coefficient (X (g' • z)) e a - coefficient (X z) e a).valuation = t ∧
        Nat.card (Set.range (fun g : Γ => digits (t + s) (entries u (X (g • z))))) ≤
          2 ^ (L * (c + 2 * s)) := by
  simp only [agree_iff] at hbad
  obtain ⟨n, hnq, hall, g, hg⟩ := minimum_depth hbad
  obtain ⟨hn, hp⟩ := depth_powers hb (agree_iff.mp (h₄ g)) hg
  let g' := g ^ (2 ^ (max s n - n))
  have hh : ExactDepth (max s n) (entries u (X (g' • z))) (entries u (X z)) := by
    have hmove := hp (max s n - n)
    rw [show n + (max s n - n) = max s n by omega] at hmove
    exact hmove
  have hx : Normalized (X z) e w b := by simpa using hnorm 1
  obtain ⟨_, a, ha, hne, hlo, hhi⟩ := first_discrepancy hu hx (hnorm g') hd
    (agree_iff.mpr hh.1.symm) (agree_iff.not.mpr (Ne.symm hh.2))
  let t := (coefficient (X (g' • z)) e a - coefficient (X z) e a).valuation
  have hfixed : ∀ g : Γ, Agree (red n) u (X (g • z)) (X z) := fun g => agree_iff.mpr (hall g)
  refine ⟨n, hnq, hn, hfixed, g', hh, a, ha, t, hlo, hhi, hne, rfl, ?_⟩
  have hnM : n ≤ t + s := (le_max_right s n).trans (hlo.trans (Nat.le_add_right t s))
  refine (tuple_orbit_bound hnM hfixed).trans (Nat.pow_le_pow_right (by decide) ?_)
  apply Nat.mul_le_mul_left
  change t ≤ max s n + (gram (X z) w b).det.valuation at hhi
  omega

/-- The scale contradiction in Proposition 2.3. The comparison input is
the `s = o(r)` estimate for each fixed word whenever an orbit of the
indicated size contains such a discrepancy. This estimate requires both
the arithmetic returns and Lemma 2.2. No height or transport theorem
is asserted here. The groups may vary with the scale. -/
theorem eventual_congruence {I : Type*} {G : I → Type*} [∀ i, Group (G i)]
    [∀ i, MulAction (G i) Z] (l : Filter I) {u : H → W}
    (hu : Subgroup.closure (Set.range u) = ⊤)
    {X : Z → Pointed W D ℤ_[2]} {z : Z} {e : D} {w : T → W} {b : D → T → ℤ_[2]}
    (hnorm : ∀ i (g : G i), Normalized (X (g • z)) e w b)
    (hd : (gram (X z) w b).det ≠ 0)
    (h₄ : ∀ i (g : G i), Agree (red 2) u (X (g • z)) (X z))
    (hb : ∀ i (g : G i), DisplacementBound (fun y => entries u (X y)) (g • ·))
    (s q : I → ℕ) (r : I → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (hlarge : ∀ᶠ i in l, 1 ≤ s i ∧ δ * r i ≤ (s i : ℝ))
    (hcomp :
      let c := (gram (X z) w b).det.valuation
      let L := Fintype.card H * Fintype.card D ^ 2 + Fintype.card D
      ∀ a ∈ tests u w, ∀ ε : ℝ, 0 < ε → ∀ᶠ i in l, ∀ (g : G i) (t : ℕ),
        1 ≤ s i → s i ≤ t → t ≤ max (s i) (q i) + c →
        coefficient (X (g • z)) e a ≠ coefficient (X z) e a →
        (coefficient (X (g • z)) e a - coefficient (X z) e a).valuation = t →
        Nat.card (Set.range (fun h : G i => digits (t + s i) (entries u (X (h • z))))) ≤
          2 ^ (L * (c + 2 * s i)) → (s i : ℝ) < ε * r i) :
    ∀ᶠ i in l, ∀ g : G i, Agree (red (q i)) u (X (g • z)) (X z) ∧
      ∀ a, red (q i) (coefficient (X (g • z)) e a) = red (q i) (coefficient (X z) e a) := by
  have h := (Filter.eventually_all_finset (tests u w)).mpr (fun a ha => hcomp a ha δ hδ)
  refine (hlarge.and h).mono ?_
  rintro i ⟨⟨hs, hr⟩, hi⟩ g
  have ha : Agree (red (q i)) u (X (g • z)) (X z) := by
    by_contra hbad
    obtain ⟨n, hn, _, _, y, _, a, ha, t, ht, ht', hne, hval, hsize⟩ :=
      discrepancy_and_orbit_bound hu (hnorm i) hd (h₄ i) (hb i) (s i) (q i) ⟨g, hbad⟩
    exact (not_lt_of_ge hr) (hi a ha y t hs (by omega) (by omega) hne hval hsize)
  exact ⟨ha, all_words hu ha e⟩

end Returns

/-! ## Unbounded precision on a fixed subgroup -/

section Invariance

variable {W D H Γ F : Type*} [Group W] [Fintype D] [DecidableEq D]
  [Group Γ] [TopologicalSpace F] [MulAction Γ (F → ℤ_[2])]

/-- Final fixed-group argument of Proposition 2.3. Continuity and density
extend equality on ordinary words to the completed domain. The *same*
finite-index subgroup must fix the tuples at unbounded precisions. -/
theorem finite_character_orbit {u : H → W} (hu : Subgroup.closure (Set.range u) = ⊤)
    (S : Subgroup Γ) [S.FiniteIndex] (ι : W → F) (hdense : DenseRange ι)
    (χ : F → ℤ_[2]) (hχ : Continuous χ) (hcont : ∀ g : S, Continuous ((g : Γ) • χ))
    (X : Pointed W D ℤ_[2]) (Y : S → Pointed W D ℤ_[2]) (e : D)
    (hX : ∀ a, coefficient X e a = χ (ι a))
    (hY : ∀ g : S, ∀ a, coefficient (Y g) e a = ((g : Γ) • χ) (ι a))
    (hprec : ∀ n, ∃ m ≥ n, ∀ g : S, Agree (red m) u (Y g) X) :
    S ≤ MulAction.stabilizer Γ χ ∧ (MulAction.orbit Γ χ).Finite := by
  have hs : S ≤ MulAction.stabilizer Γ χ := by
    intro g hg
    change g • χ = χ
    let a : S := ⟨g, hg⟩
    apply hdense.equalizer (hcont a) hχ
    funext w
    change ((a : Γ) • χ) (ι w) = χ (ι w)
    rw [← hY, ← hX]
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    obtain ⟨m, hm, ha⟩ := hprec n
    exact lower_precision hm (all_words hu (ha a) e w)
  haveI : (MulAction.stabilizer Γ χ).FiniteIndex := Subgroup.finiteIndex_of_le hs
  haveI : Finite (MulAction.orbit Γ χ) :=
    Finite.of_injective _ (MulAction.orbitEquivQuotientStabilizer Γ χ).injective
  exact ⟨hs, Set.toFinite _⟩

end Invariance

end
end ZilberPink.Trace
