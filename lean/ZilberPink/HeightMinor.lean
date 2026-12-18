import ZilberPink.HeightPartial
import ZilberPink.MinorGap

/-!
# Affine heights of polynomial determinants

At each index the entries are defined over a common number
field with a single complex embedding. The costs of products
and determinants grow at most polynomially in the individual
degree and height bounds when the matrix size and the number
of variables are fixed. A gap for all low polynomials therefore
suffices for the gap on a varying choice of minors.
-/

namespace ZilberPink.Precision

open MvPolynomial Filter

variable {I J V K : Type} [Field K] [NumberField K]

/-- A bound on all coefficient heights in the given normalization. -/
def CoeffHeight (p : MvPolynomial V K) (h : ℕ) : Prop := ∀ e, HeightLE (p.coeff e) h

namespace CoeffHeight

variable {p q : MvPolynomial V K} {h k : ℕ}

theorem mono (hp : CoeffHeight p h) (hk : h ≤ k) : CoeffHeight p k :=
  fun e => (hp e).mono hk

theorem zero (h : ℕ) : CoeffHeight (0 : MvPolynomial V K) h := by
  intro e
  rw [coeff_zero]
  exact HeightLE.zero _

theorem one (h : ℕ) : CoeffHeight (1 : MvPolynomial V K) h := by
  classical
  intro e
  rw [coeff_one]
  split
  · exact HeightLE.one _
  · exact HeightLE.zero _

theorem neg (hp : CoeffHeight p h) : CoeffHeight (-p) h := by
  intro e
  rw [coeff_neg]
  exact (hp e).neg

theorem add (hp : CoeffHeight p h) (hq : CoeffHeight q k) : CoeffHeight (p + q) (h + k + 1) := by
  intro e
  rw [coeff_add]
  exact (hp e).add (hq e)

theorem sum (s : Finset I) {f : I → MvPolynomial V K} (hf : ∀ i ∈ s, CoeffHeight (f i) h) :
    CoeffHeight (∑ i ∈ s, f i) (s.card * (h + 1)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero (V := V) (K := K) 0
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.succ_mul]
    apply ((hf i (Finset.mem_insert_self ..)).add (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)))).mono
    omega

theorem mul (hp : CoeffHeight p h) (hq : CoeffHeight q k) :
    CoeffHeight (p * q) (p.support.card * (h + k + 1)) := by
  classical
  have he : p * q = ∑ a ∈ p.support, monomial a (p.coeff a) * q := by
    rw [← Finset.sum_mul, ← p.as_sum]
  rw [he]
  apply CoeffHeight.sum
  intro a _ e
  rw [coeff_monomial_mul']
  split
  · exact (hp a).mul (hq _)
  · exact HeightLE.zero _

omit [NumberField K] in
private theorem card_bound [Fintype V] {D : ℕ} (hd : p.totalDegree ≤ D) :
    p.support.card ≤ (D + 1) ^ Fintype.card V := by
  classical
  let code (e : p.support) (i : V) : Fin (D + 1) :=
    ⟨e.val i, Nat.lt_succ_of_le ((monomial_le_degreeOf i e.property).trans
      ((degreeOf_le_totalDegree p i).trans hd))⟩
  have hi : Function.Injective code := by
    intro e e' he
    exact Subtype.ext (Finsupp.ext (fun i => congrArg Fin.val (congrFun he i)))
  simpa using Fintype.card_le_of_injective code hi

theorem prod [Fintype V] {D : ℕ} (s : Finset I) {f : I → MvPolynomial V K}
    (hd : ∀ i ∈ s, (f i).totalDegree ≤ D) (hf : ∀ i ∈ s, CoeffHeight (f i) h) :
    CoeffHeight (∏ i ∈ s, f i) (((D + 1) ^ Fintype.card V * (h + 2)) ^ s.card) := by
  classical
  let a := (D + 1) ^ Fintype.card V * (h + 2)
  have ha : 1 ≤ a := by unfold a; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  change CoeffHeight _ (a ^ s.card)
  induction s using Finset.induction_on with
  | empty => simpa using one (V := V) (K := K) 1
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, pow_succ']
    have h₁ := hf i (Finset.mem_insert_self ..)
    have h₂ := ih (fun j hj => hd j (Finset.mem_insert_of_mem hj))
      (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    apply (h₁.mul h₂).mono
    have hb : 1 ≤ a ^ s.card := one_le_pow₀ ha
    have hc : h + a ^ s.card + 1 ≤ (h + 2) * a ^ s.card := by
      nlinarith [Nat.mul_le_mul_left h hb]
    exact (Nat.mul_le_mul (card_bound (hd i (Finset.mem_insert_self ..))) hc).trans_eq (mul_assoc ..).symm

end CoeffHeight

/-- A polynomial bound in `D` and `h` when the dimensions are fixed. -/
def detCost (m k p D h : ℕ) : ℕ := p * (((D + 1) ^ m * (h + 2)) ^ k + 1)

theorem determinant_bounds [Fintype V] [Fintype I] [DecidableEq I]
    (A : Matrix I I (MvPolynomial V K)) {D h : ℕ}
    (hd : ∀ i j, (A i j).totalDegree ≤ D) (hh : ∀ i j, CoeffHeight (A i j) h) :
    A.det.totalDegree ≤ Fintype.card I * D ∧
      CoeffHeight A.det (detCost (Fintype.card V) (Fintype.card I) (Fintype.card (Equiv.Perm I)) D h) := by
  let k := ((D + 1) ^ Fintype.card V * (h + 2)) ^ Fintype.card I
  have hb (σ : Equiv.Perm I) :
      (Equiv.Perm.sign σ • ∏ i, A (σ i) i).totalDegree ≤ Fintype.card I * D ∧
        CoeffHeight (Equiv.Perm.sign σ • ∏ i, A (σ i) i) k := by
    have h₁ : (∏ i, A (σ i) i).totalDegree ≤ Fintype.card I * D := by
      apply (totalDegree_finsetProd ..).trans
      calc
        _ ≤ ∑ _ : I, D := Finset.sum_le_sum fun i _ => hd (σ i) i
        _ = _ := by simp
    have h₂ : CoeffHeight (∏ i, A (σ i) i) k :=
      CoeffHeight.prod Finset.univ (fun i _ => hd (σ i) i) (fun i _ => hh (σ i) i)
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · simpa [hs] using And.intro h₁ h₂
    · simpa [hs, Units.smul_def, totalDegree_neg] using And.intro h₁ h₂.neg
  rw [Matrix.det_apply]
  exact ⟨totalDegree_finsetSum_le (fun σ _ => (hb σ).1), CoeffHeight.sum Finset.univ (fun σ _ => (hb σ).2)⟩

/-- Low polynomials with a single number field and complex embedding
at each index. The common field and embedding can vary with the index. -/
def LowMatrix (l : Filter ℕ) (u : ℕ → ℕ) (F : ℕ → Matrix I J (MvPolynomial V ℂ)) : Prop :=
  ∃ D d h : ℕ → ℕ, Subpower l D u ∧ Subpower l d u ∧ Subpower l h u ∧
    ∀ᶠ n in l, ∃ (K : Type) (_ : Field K) (_ : NumberField K) (σ : K →+* ℂ)
      (Q : Matrix I J (MvPolynomial V K)), Module.finrank ℚ K ≤ d n ∧
      ∀ i j, (Q i j).totalDegree ≤ D n ∧ CoeffHeight (Q i j) (h n) ∧ F n i j = map σ (Q i j)

variable {l : Filter ℕ} {u : ℕ → ℕ} {F : ℕ → Matrix I J (MvPolynomial V ℂ)}

theorem LowMatrix.entry (hF : LowMatrix l u F) (i : I) (j : J) :
    LowHeight l u (fun n => F n i j) := by
  obtain ⟨D, d, h, hD, hd, hh, hrep⟩ := hF
  refine ⟨D, d, h, hD, hd, hh, ?_⟩
  filter_upwards [hrep] with n hn
  obtain ⟨K, hK, hN, σ, Q, hk, hq⟩ := hn
  exact ⟨K, hK, hN, σ, Q i j, hk, hq i j⟩

theorem LowMatrix.submatrix {I' J' : Type} (hF : LowMatrix l u F)
    (row : ℕ → I' → I) (col : ℕ → J' → J) :
    LowMatrix l u (fun n => (F n).submatrix (row n) (col n)) := by
  obtain ⟨D, d, h, hD, hd, hh, hrep⟩ := hF
  refine ⟨D, d, h, hD, hd, hh, ?_⟩
  filter_upwards [hrep] with n hn
  obtain ⟨K, hK, hN, σ, Q, hk, hq⟩ := hn
  exact ⟨K, hK, hN, σ, Q.submatrix (row n) (col n), hk, fun i j => hq (row n i) (col n j)⟩

/-- Each entry can be differentiated in its own variable. -/
theorem LowMatrix.pderiv (hF : LowMatrix l u F) (hu : Tendsto u l atTop) (a : ℕ → I → J → V) :
    LowMatrix l u (fun n i j => MvPolynomial.pderiv (a n i j) (F n i j)) := by
  obtain ⟨D, d, h, hD, hd, hh, hrep⟩ := hF
  refine ⟨D, d, fun n => h n + D n, hD, hd, hh.add hu hD, ?_⟩
  filter_upwards [hrep] with n hn
  obtain ⟨K, hK, hN, σ, Q, hk, hq⟩ := hn
  letI := hK
  letI := hN
  refine ⟨K, hK, hN, σ, fun i j => MvPolynomial.pderiv (a n i j) (Q i j), hk, fun i j => ?_⟩
  obtain ⟨ht, hc, he⟩ := hq i j
  refine ⟨(totalDegree_pderiv_le _ _).trans ht, height_pderiv_le ht hc _, ?_⟩
  rw [he, pderiv_map]

theorem LowMatrix.det [Fintype V] [Fintype I] [DecidableEq I] {A : ℕ → Matrix I I (MvPolynomial V ℂ)}
    (hA : LowMatrix l u A) (hu : Tendsto u l atTop) : LowHeight l u (fun n => (A n).det) := by
  obtain ⟨D, d, h, hD, hd, hh, hrep⟩ := hA
  let m := Fintype.card V
  let k := Fintype.card I
  let p := Fintype.card (Equiv.Perm I)
  have hc : Subpower l (fun n => detCost m k p (D n) (h n)) u := by
    have h₁ := (hD.add hu (subpower_const hu 1)).pow m
    have h₂ := hh.add hu (subpower_const hu 2)
    exact (subpower_const hu p).mul (((h₁.mul h₂).pow k).add hu (subpower_const hu 1))
  refine ⟨fun n => k * D n, d, fun n => detCost m k p (D n) (h n),
    (subpower_const hu k).mul hD, hd, hc, ?_⟩
  filter_upwards [hrep] with n hn
  obtain ⟨K, hK, hN, σ, Q, hk, hq⟩ := hn
  letI := hK
  letI := hN
  obtain ⟨h₁, h₂⟩ := determinant_bounds Q (fun i j => (hq i j).1) (fun i j => (hq i j).2.1)
  refine ⟨K, hK, hN, σ, Q.det, hk, h₁, h₂, ?_⟩
  rw [RingHom.map_det]
  exact congrArg Matrix.det (Matrix.ext (fun i j => (hq i j).2.2))

/-- There is no need for an additional gap on minors when there
is already a gap on all low polynomials at `z`. -/
theorem evalMinor_inverse_of_low_gap [Fintype V] {L : Ultrafilter ℕ} {g : ℝ} {k : ℕ}
    {z w : ℕ → V → ℂ} (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hF : LowMatrix L u F)
    (hz : ∀ i, Moderate L u g (fun n => z n i))
    (hdiff : ∀ i, Negligible L u g (fun n => z n i - w n i))
    (row : ℕ → Fin k → I) (col : ℕ → Fin k → J)
    (hn : ∀ᶠ n in (L : Filter ℕ), (evalMinor F row col z n).det ≠ 0)
    (hgap : ∀ f : ℕ → MvPolynomial V ℂ, LowHeight L u f →
      Negligible L u g (fun n => eval (z n) (f n)) → ∀ᶠ n in (L : Filter ℕ), eval (z n) (f n) = 0) :
    (∀ᶠ n in (L : Filter ℕ), (evalMinor F row col w n).det ≠ 0) ∧
      Moderate L u g (fun n => (evalMinor F row col w n).det⁻¹) ∧
      ∀ i j, Moderate L u g (fun n => (evalMinor F row col w n)⁻¹ i j) := by
  let A := fun n => (F n).submatrix (row n) (col n)
  have ha : LowMatrix L u A := hF.submatrix row col
  have he (n : ℕ) : eval (z n) (A n).det = (evalMinor F row col z n).det :=
    (eval (z n)).map_det (A n)
  have hdet : ¬ Negligible L u g (fun n => (evalMinor F row col z n).det) := by
    apply not_negligible_of_gap hn
    simpa only [he] using hgap _ (ha.det hu.2)
  have hb (i j : Fin k) := (ha.entry i j).eval hu hz hdiff
  exact inverse_of_minor_gap hu (fun i j => (hb i j).1) (fun i j => (hb i j).2) hdet

end ZilberPink.Precision
