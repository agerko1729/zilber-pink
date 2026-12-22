import ZilberPink.AdjointMotionExpressions
import ZilberPink.FlagMatch
import ZilberPink.FlagRankClosure
import ZilberPink.LowerGrade
import ZilberPink.PeriodRationalCandidates

/-!
# Constructibility of the graded flag incidence condition

Record a splitting, a lowering gauge, their inverses and a
linear combination of the witness matrices. Test the
dimension modulo the flag by minors. Project away the
auxiliary coordinates.
-/

namespace ZilberPink.Coordinates.FlagGerm

open AffineTest AdjointMotion Set
noncomputable section
variable {r n k h : ℕ} {I : Type} {G H : (I → ℂ) → Mat r}

private theorem constant (M : Mat r) : Entries (fun _ : I → ℂ => M) :=
  fun i j => Expression.const (M i j)

private theorem prod (h : Entries G) (g : Entries H) : Entries (fun t => G t * H t) :=
  fun i j => Expression.sum (fun l => (h i l).mul (g l j))

private theorem adj (h : Entries G) : Entries (fun t => (G t).adjugate) := by
  obtain ⟨T,hT⟩ := h.matrix
  intro i j
  refine ⟨T.adjugate i j,fun x => ?_⟩
  change (G x).adjugate i j = ((MvPolynomial.eval x).mapMatrix T.adjugate) i j
  rw [(MvPolynomial.eval x).map_adjugate,hT]

private theorem projected (L : Mat r →ₗ[ℂ] Vec k) (h : Entries G) (i : Fin k) :
    Expression (fun x => L (G x) i) := by
  let E : (Fin r × Fin r → ℂ) →ₗ[ℂ] Mat r :=
    { toFun := fun v i j => v (i,j),map_add' := fun _ _ => rfl,map_smul' := fun _ _ => rfl }
  let A := LinearMap.toMatrix' (L.comp E)
  have he (x) : L (G x) i = A.mulVec (fun ij => G x ij.1 ij.2) i := by
    rw [show A = LinearMap.toMatrix' (L.comp E) from rfl,LinearMap.toMatrix'_mulVec]
    rfl
  simp only [he]
  exact Expression.sum (fun j => (Expression.const (A i j)).mul (h j.1 j.2))

private theorem equals (h : Entries G) (g : Entries H) : Test {t | G t = H t} := by
  have hh := Test.forall' fun i => Test.forall' fun j => Test.eq (h i j) (g i j)
  simpa only [Matrix.ext_iff] using hh

private theorem test_match (a : Fin r → ℤ) (h : Entries G) (g : Entries H) :
    Test {t | flagMatch a (G t) (H t) = 0} := by
  apply Test.tuple_eq _ (fun _ => Expression.const 0)
  intro ij
  unfold flagMatch
  by_cases hj : a ij.1 < a ij.2
  · simp only [if_pos hj]
    exact prod (adj h) g ij.1 ij.2
  simp only [if_neg hj]
  exact Expression.const _

private def block (a : Fin r → ℤ) (G H : Mat r) (Z : Fin n → Mat r) :
    Matrix (lowerEntries a) (Fin n) ℂ :=
  fun ij j => (G * Z j * H) ij.val.1 ij.val.2

private theorem block_rank (a : Fin r → ℤ) {H : Mat r} (hh : H.det ≠ 0) (Z : Fin n → Mat r) :
    Filtered.rank (parabolicSpace a H) (Submodule.span ℂ (range Z)) =
      ((block a H⁻¹ H Z).rank : ℤ) := by
  have he : (block a H⁻¹ H Z).col = lowerCoordinates a H ∘ Z := rfl
  rw [rank_eq_finrank_lowerCoordinates a hh,Matrix.rank_eq_finrank_span_cols,he,range_comp,Submodule.map_span]

private theorem rank_test {J : Type} [Fintype J] (M : (I → ℂ) → Matrix J (Fin n) ℂ)
    (h : ∀ u v, Expression (fun t => M t u v)) (p : ℕ) : Test {t | (M t).rank ≤ p} := by
  classical
  let e := (Fintype.equivFin J).symm
  let f := Equiv.refl (Fin n)
  let N t := (M t).submatrix e f
  have he (t) : (M t).rank ≤ p ↔
      ∀ (s : Fin (p+1) → Fin (Fintype.card J)) (u : Fin (p+1) → Fin n), ((N t).submatrix s u).det = 0 := by
    have hv : (N t).rank = (M t).rank := (M t).rank_submatrix e f
    rw [show (M t).rank ≤ p ↔ ¬p+1 ≤ (N t).rank by omega,FlagRank.rank_iff_minor]
    simp only [not_exists,not_not]
  simp only [he]
  refine Test.forall' fun s => Test.forall' fun u => Test.eq ?_ (Expression.const 0)
  apply Entries.det
  exact fun i j => h (e (s i)) (u j)

private def combinations {q : ℕ} (c : Fin q × Fin n → ℂ) (Z : Fin n → Mat r) (i : Fin q) :=
  ∑ j, c (i,j) • Z j

/-- Check all families of linear combinations that lie in the
moving subspace. Their length need only reach the dimension
of the ambient space of matrices. -/
private def bounded (a : Fin r → ℤ) (D H : Mat r) (Z : Fin n → Mat r)
    (N : Submodule ℂ (Mat r)) (p : ℕ) : Prop :=
  ∀ q : Fin (Module.finrank ℂ (Mat r)+1), ∀ c : Fin q.val × Fin n → ℂ,
    (∀ i, combinations c Z i ∈ N) → (block a D H (combinations c Z)).rank ≤ p

private theorem bounded_iff (a : Fin r → ℤ) (H : Mat r) (hh : H.det ≠ 0) (Z : Fin n → Mat r)
    (N : Submodule ℂ (Mat r)) (p : ℕ) :
    bounded a H⁻¹ H Z N p ↔
      Filtered.rank (parabolicSpace a H) (Submodule.span ℂ (range Z) ⊓ N) ≤ p := by
  classical
  let K := Submodule.span ℂ (range Z) ⊓ N
  constructor
  · intro h
    let q : Fin (Module.finrank ℂ (Mat r)+1) := ⟨Module.finrank ℂ K,Nat.lt_succ_of_le (Submodule.finrank_le _)⟩
    let e := Module.finBasis ℂ K
    let V (i : Fin q.val) := (e i).val
    have hK : Submodule.span ℂ (range V) = K := by
      change Submodule.span ℂ (range (K.subtype ∘ e)) = K
      rw [range_comp,←Submodule.map_span,e.span_eq,Submodule.map_top,Submodule.range_subtype]
    choose c hc using fun i : Fin q.val => (Submodule.mem_span_range_iff_exists_fun ℂ).mp (e i).property.1
    let u : Fin q.val × Fin n → ℂ := fun ij => c ij.1 ij.2
    have hu : combinations u Z = V := funext hc
    have hs := h q u (by rw [hu]; exact fun i => (e i).property.2)
    rw [hu] at hs
    change Filtered.rank _ K ≤ _
    rw [←hK,block_rank a hh]
    exact_mod_cast hs
  intro h q c hc
  have he : Submodule.span ℂ (range (combinations c Z)) ≤ K := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact ⟨(Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨fun j => c (i,j),rfl⟩,hc i⟩
  have hs := (Filtered.rank_mono _ he).trans h
  rw [block_rank a hh] at hs
  exact_mod_cast hs

private theorem subspace_test (N : Submodule ℂ (Mat r)) (h : Entries G) :
    Test {t | G t ∈ N} := by
  let E := (Module.finBasis ℂ ((Mat r) ⧸ N)).equivFun
  let L := E.toLinearMap.comp N.mkQ
  have he : L.ker = N := by simp [L,LinearMap.ker_comp]
  have hm := Test.tuple_eq (fun i => projected L h i) (fun _ => Expression.const 0)
  convert hm using 1
  ext x
  change G x ∈ N ↔ G x ∈ L.ker
  rw [he]

private theorem lift_entries {J : Type} (h : Entries G) :
    Entries (fun t : I ⊕ J → ℂ => G (t ∘ Sum.inl)) := by
  intro i j
  obtain ⟨q,hq⟩ := h i j
  refine ⟨MvPolynomial.rename Sum.inl q,fun t => ?_⟩
  rw [MvPolynomial.eval_rename,hq]

private theorem bounded_test [Finite I] (a : Fin r → ℤ) (h : Entries G) (g : Entries H)
    (Z : Fin n → (I → ℂ) → Mat r) (hz : ∀ j, Entries (Z j)) (N : Submodule ℂ (Mat r)) (p : ℕ) :
    Test {t | bounded a (G t) (H t) (fun j => Z j t) N p} := by
  classical
  unfold bounded
  apply Test.forall'
  intro q
  apply Test.for_all
  let J := I ⊕ (Fin q.val × Fin n)
  let T (i : Fin q.val) (t : J → ℂ) := combinations (t ∘ Sum.inr) (fun j => Z j (t ∘ Sum.inl)) i
  have ht (i) : Entries (T i) := by
    intro j l
    simp only [T,combinations,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Function.comp_apply]
    exact Expression.sum (fun m => (Expression.proj (Sum.inr (i,m) : J)).mul (lift_entries (hz m) j l))
  have hsub := Test.forall' (fun i => subspace_test N (ht i))
  have hr := rank_test (fun t => block a (G (t ∘ Sum.inl)) (H (t ∘ Sum.inl)) (fun i => T i t))
    (fun ij i => prod (prod (lift_entries h) (ht i)) (lift_entries g) ij.val.1 ij.val.2) p
  convert hsub.compl.union hr using 1
  ext t
  exact imp_iff_not_or

private abbrev Aux (r n : ℕ) := (Fin 4 × Fin r × Fin r) ⊕ Fin n
private def frame (y : Aux r n → ℂ) (t : Fin 4) : Mat r := fun i j => y (.inl (t,i,j))
private def diag (w : ℤ) (a : Fin r → ℤ) : Mat r := Matrix.diagonal (fun j => ((2*a j - w : ℤ) : ℂ))

variable (N : Submodule ℂ (Mat r)) (w : ℤ) (a : Fin r → ℤ) (B : Mat r) (L : Mat r →ₗ[ℂ] Vec k)
    (z : Fin n → Fin r → Fin r → Fin h) (p : ℕ)

def columns (v : Fin h → ℂ) (u : Fin n) : Mat r := fun i j => v (z u i j)

private def incidence (u : Vec (h+k)) (y : Aux r n → ℂ) : Prop :=
  let T := frame y
  let Z := columns z (u ∘ Fin.castAdd k)
  T 0 * T 1 = 1 ∧ T 2 * T 3 = 1 ∧
  (∀ ij : {ij : Fin r × Fin r // a ij.2 ≤ a ij.1}, T 2 ij.val.1 ij.val.2 = (1 : Mat r) ij.val.1 ij.val.2) ∧
  flagMatch a (T 0) (B * T 3) = 0 ∧
  (∑ j, y (.inr j) • Z j) = T 0 * diag w a * T 1 ∧
  T 0 * diag w a * T 1 - grade w a B ∈ N ∧
  bounded a (T 1) (T 0) Z N p ∧
  u ∘ Fin.natAdd h = L (B * T 3 * diag w a * (T 2 * B⁻¹) - grade w a B)

private theorem incidence_test : Test {u | ∃ y, incidence N w a B L z p u y} := by
  apply Test.for_some
  let J := Fin (h+k) ⊕ Aux r n
  let T (l : Fin 4) (v : J → ℂ) := frame (v ∘ Sum.inr) l
  let Z (l : Fin n) (v : J → ℂ) := columns z (v ∘ Sum.inl ∘ Fin.castAdd k) l
  have ht (l) : Entries (T l) := fun i j => Expression.proj (Sum.inr (.inl (l,i,j)) : J)
  have hz (l) : Entries (Z l) := fun i j => Expression.proj (Sum.inl (Fin.castAdd k (z l i j)) : J)
  have hs : Entries (fun v => ∑ j, v (.inr (.inr j)) • Z j v) := by
    intro i j
    simp only [Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact Expression.sum (fun l => (Expression.proj (Sum.inr (.inr l) : J)).mul (hz l i j))
  have hm := prod (prod (prod (constant B) (ht 3)) (constant (diag w a))) (prod (ht 2) (constant B⁻¹))
  unfold incidence
  refine (equals (prod (ht 0) (ht 1)) (constant 1)).inter ?_
  refine (equals (prod (ht 2) (ht 3)) (constant 1)).inter ?_
  refine (Test.forall' (fun ij : {ij : Fin r × Fin r // a ij.2 ≤ a ij.1} =>
    Test.eq (ht 2 ij.val.1 ij.val.2) (Expression.const ((1 : Mat r) ij.val.1 ij.val.2)))).inter ?_
  refine (test_match a (ht 0) (prod (constant B) (ht 3))).inter ?_
  refine (equals hs (prod (prod (ht 0) (constant (diag w a))) (ht 1))).inter ?_
  have hD := prod (prod (ht 0) (constant (diag w a))) (ht 1)
  refine (subspace_test N (G:=fun v => T 0 v * diag w a * T 1 v - grade w a B)
    (fun i j => (hD i j).sub (Expression.const (grade w a B i j)))).inter ?_
  refine (bounded_test a (ht 1) (ht 0) Z hz N p).inter ?_
  refine Test.tuple_eq (fun i => Expression.proj (Sum.inl (Fin.natAdd h i) : J)) ?_
  exact fun l => projected L (fun i j => (hm i j).sub (Expression.const (grade w a B i j))) l

/-- A frame realizing the flag, with grading in the specified span. -/
def Realizes (v : Vec h) (x : Vec k) : Prop :=
  ∃ H R : Mat r, H.det ≠ 0 ∧ R.det ≠ 0 ∧
    (∀ i j, a j ≤ a i → R i j = (1 : Mat r) i j) ∧
    (∀ l, step a H l = step a (B * R⁻¹) l) ∧
    grade w a H ∈ Submodule.span ℂ (range (columns z v)) ∧
    grade w a H - grade w a B ∈ N ∧
    Filtered.rank (parabolicSpace a H) (Submodule.span ℂ (range (columns z v)) ⊓ N) ≤ p ∧
    x = L (grade w a (B * R⁻¹) - grade w a B)

private theorem decode (hb : B.det ≠ 0) (u : Vec (h+k)) :
    (∃ y, incidence N w a B L z p u y) ↔
    Realizes N w a B L z p (u ∘ Fin.castAdd k) (u ∘ Fin.natAdd h) := by
  classical
  let Z := columns z (u ∘ Fin.castAdd k)
  have hd (R : Mat r) (hr : R.det ≠ 0) : (B * R⁻¹).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero hb (R.isUnit_nonsing_inv_det (isUnit_iff_ne_zero.mpr hr)).ne_zero
  have he (R : Mat r) (hr : R.det ≠ 0) :
      grade w a (B * R⁻¹) = B * R⁻¹ * diag w a * (R * B⁻¹) := by
    rw [grade,Matrix.mul_inv_rev,Matrix.nonsing_inv_nonsing_inv R (isUnit_iff_ne_zero.mpr hr)]
    rfl
  constructor
  · rintro ⟨y,hH,hR,hl,hf,hg,hn,hp,hx⟩
    let H := frame y 0
    let R := frame y 2
    have hh : H.det ≠ 0 := Matrix.det_ne_zero_of_right_inverse hH
    have hr : R.det ≠ 0 := Matrix.det_ne_zero_of_right_inverse hR
    have hu : frame y 1 = H⁻¹ := (Matrix.inv_eq_right_inv hH).symm
    have hv : frame y 3 = R⁻¹ := (Matrix.inv_eq_right_inv hR).symm
    rw [hv] at hf hx
    rw [hu] at hg hn hp
    refine ⟨H,R,hh,hr,fun i j h => hl ⟨(i,j),h⟩,(flagMatch_eq_zero a hh (hd R hr)).mp hf,
      (Submodule.mem_span_range_iff_exists_fun ℂ).mpr ⟨_,hg⟩,hn,(bounded_iff a H hh Z N p).mp hp,?_⟩
    rw [he R hr]
    exact hx
  rintro ⟨H,R,hh,hr,hl,hf,hg,hn,hp,hx⟩
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hg
  let y : Aux r n → ℂ := Sum.elim (fun u => (![H,H⁻¹,R,R⁻¹] u.1) u.2.1 u.2.2) c
  refine ⟨y,H.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hh),R.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hr),
    fun ij => hl _ _ ij.property,(flagMatch_eq_zero a hh (hd R hr)).mpr hf,hc,hn,(bounded_iff a H hh Z N p).mpr hp,?_⟩
  change u ∘ Fin.natAdd h = L (B * R⁻¹ * diag w a * (R * B⁻¹) - grade w a B)
  rw [←he R hr,hx]

theorem realizes_test (hb : B.det ≠ 0) :
    Test {u | Realizes N w a B L z p (u ∘ Fin.castAdd k) (u ∘ Fin.natAdd h)} := by
  simpa only [decode N w a B L z p hb] using incidence_test N w a B L z p

end
end ZilberPink.Coordinates.FlagGerm
