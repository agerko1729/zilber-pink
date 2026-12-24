import ZilberPink.PeriodRationalCandidates
import ZilberPink.Filtered
import ZilberPink.OrbitRank
import ZilberPink.PeriodBounds.Witnesses
import ZilberPink.PeriodBounds.FlagLine

/-!
# Algebraic incidence for period flags

A constant space of matrices contains the grading and has bounded
rank modulo the flag stabilizer. Along a germ the resulting bound
on the algebraic dimension of the flag line does not require a
continuous choice of frames.
-/

/-! ## Constructible dimension tests for families of matrix spaces -/

namespace ZilberPink.AffineTest

open Coordinates Set Module
noncomputable section

variable {I : Type} {r : ℕ}

theorem Test.equiv {P Q : (I → ℂ) → Prop} (h : Test {x | P x})
    (he : ∀ x, P x ↔ Q x) : Test {x | Q x} := by
  rwa [show {x | Q x} = {x | P x} from Set.ext fun x => (he x).symm]

theorem Test.matrix_eq {u v : (I → ℂ) → Mat r}
    (hu : ∀ i j, Expression (fun x => u x i j)) (hv : ∀ i j, Expression (fun x => v x i j)) :
    Test {x | u x = v x} :=
  (Test.forall' fun i => Test.forall' fun j => Test.eq (hu i j) (hv i j)).equiv
    fun _ => ⟨Matrix.ext, fun h i j => congrFun (congrFun h i) j⟩

private theorem independent_test [Finite I] {d : ℕ} {v : (I → ℂ) → Fin d → Mat r}
    (hv : ∀ k i j, Expression (fun x => v x k i j)) : Test {x | LinearIndependent ℂ (v x)} := by
  simp_rw [Fintype.linearIndependent_iff]
  apply Test.for_all
  have h (k i j) : Expression (fun z : I ⊕ Fin d → ℂ => v (z ∘ Sum.inl) k i j) := by
    obtain ⟨p, hp⟩ := hv k i j
    simp_rw [hp]
    exact Expression.polynomial (fun l => Expression.proj (Sum.inl l)) p
  have he : Test {z : I ⊕ Fin d → ℂ | ∑ k, z (.inr k) • v (z ∘ Sum.inl) k = 0} := by
    refine Test.matrix_eq (fun i j => ?_) (fun _ _ => Expression.const 0)
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    exact Expression.sum fun k => (Expression.proj _).mul (h k i j)
  have hz : Test {z : I ⊕ Fin d → ℂ | ∀ k, z (.inr k) = 0} :=
    Test.forall' fun k => Test.eq (Expression.proj _) (Expression.const _)
  exact (he.compl.union hz).equiv fun _ => imp_iff_not_or.symm

private theorem le_dim_iff (M : Submodule ℂ (Mat r)) (d : ℕ) :
    d ≤ finrank ℂ M ↔ ∃ v : Fin d → Mat r, (∀ i, v i ∈ M) ∧ LinearIndependent ℂ v := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_finrank h
    exact ⟨fun i => (v i).val, fun i => (v i).property, hv.map' M.subtype M.ker_subtype⟩
  rintro ⟨v, hm, hv⟩
  let u : Fin d → M := fun i => ⟨v i, hm i⟩
  have h : LinearIndependent ℂ u := LinearIndependent.of_comp M.subtype hv
  simpa using h.fintype_card_le_finrank

def MembershipTest (M : (I → ℂ) → Submodule ℂ (Mat r)) : Prop :=
  Test {z : I ⊕ (Fin r × Fin r) → ℂ | (fun i j => z (.inr (i,j))) ∈ M (z ∘ Sum.inl)}

private theorem ge_test [Finite I] {M : (I → ℂ) → Submodule ℂ (Mat r)}
    (h : MembershipTest M) (d : ℕ) : Test {x | d ≤ finrank ℂ (M x)} := by
  let J := Fin d × Fin r × Fin r
  let v (y : J → ℂ) (k : Fin d) : Mat r := fun i j => y (k,i,j)
  have hm (k) : Test {z : I ⊕ J → ℂ | v (z ∘ Sum.inr) k ∈ M (z ∘ Sum.inl)} := by
    let u : I ⊕ (Fin r × Fin r) → I ⊕ J := Sum.map id (fun p => (k,p))
    exact Test.preimage h (f := fun z => z ∘ u) fun j => Expression.proj (u j)
  have hi : Test {z : I ⊕ J → ℂ | LinearIndependent ℂ (v (z ∘ Sum.inr))} :=
    independent_test fun _ _ _ => Expression.proj _
  have he : Test {x | ∃ y, (∀ k, v y k ∈ M x) ∧ LinearIndependent ℂ (v y)} :=
    Test.for_some ((Test.forall' hm).inter hi)
  refine he.equiv fun x => ?_
  rw [le_dim_iff]
  exact ⟨fun ⟨y, hy⟩ => ⟨v y, hy⟩, fun ⟨w, hw⟩ => ⟨fun j => w j.1 j.2.1 j.2.2, hw⟩⟩

private theorem dim_test [Finite I] {M : (I → ℂ) → Submodule ℂ (Mat r)}
    (h : MembershipTest M) (d : ℕ) : Test {x | finrank ℂ (M x) = d} :=
  ((ge_test h d).inter (ge_test h (d+1)).compl).equiv fun x => by
    change (d ≤ finrank ℂ (M x) ∧ ¬d+1 ≤ finrank ℂ (M x)) ↔ finrank ℂ (M x) = d
    omega

/-- Constructible membership suffices for a filtered-rank bound.
The two dimensions can jump independently. -/
theorem Test.filtered_rank [Finite I] {M F : (I → ℂ) → Submodule ℂ (Mat r)}
    (hM : MembershipTest M) (hF : MembershipTest F) (q : ℤ) :
    Test {x | Filtered.rank (F x) (M x) ≤ q} := by
  let N := Fin (finrank ℂ (Mat r) + 1)
  let J := {p : N × N // (p.1.val : ℤ) - p.2.val ≤ q}
  have h : MembershipTest (fun x => M x ⊓ F x) := Test.inter hM hF
  have ht : Test {x | ∃ p : J, finrank ℂ (M x) = p.val.1.val ∧
      finrank ℂ ↥(M x ⊓ F x) = p.val.2.val} :=
    Test.exists' fun p => (dim_test hM p.val.1.val).inter (dim_test h p.val.2.val)
  refine ht.equiv fun x => ?_
  constructor
  · rintro ⟨p, h₁, h₂⟩
    rw [Filtered.rank, h₁, h₂]
    exact p.property
  let size (U : Submodule ℂ (Mat r)) : N := ⟨finrank ℂ U, Nat.lt_succ_of_le (Submodule.finrank_le U)⟩
  exact fun hq => ⟨⟨(size (M x), size (M x ⊓ F x)), hq⟩, rfl, rfl⟩

end
end ZilberPink.AffineTest

/-! ## Constructible incidence for filtered fixed spaces and flag lines -/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Topology AffineTest GradeProjection Matrix
noncomputable section

variable {B : ModelObj} {r m : ℕ} (a : Fin r → ℤ) (weight q : ℤ)

/-- The fixed space contains the grading and has bounded rank modulo
the parabolic. The image of the flag line contains the prescribed vector. -/
def orbitIncidence (w : B.X → Vec m) (D : B.X → Mat (r*r))
    (R : B.X → Matrix (Fin m) (Fin (FlagLine.size a)) ℂ) : Set B.X :=
  {x | ∃ S : Mat r, S.det ≠ 0 ∧ grade weight a S ∈ fixedSpace (D x) ∧
    Filtered.rank (parabolicSpace a S) (fixedSpace (D x)) ≤ q ∧
    ∃ c : ℂ, w x = c • (R x).mulVec (FlagLine.generator a S)}

namespace OrbitTest

variable {I : Type}

private def Entries (S : (I → ℂ) → Mat r) := ∀ i j, Expression (fun x => S x i j)

variable {S T : (I → ℂ) → Mat r} {D : (I → ℂ) → Mat (r*r)}

private theorem Entries.mul (hS : Entries S) (hT : Entries T) :
    Entries (fun x => S x * T x) :=
  fun i j => Expression.sum fun k => (hS i k).mul (hT k j)

private theorem Entries.extend {J : Type} (hS : Entries S) :
    Entries (fun z : I ⊕ J → ℂ => S (z ∘ Sum.inl)) := by
  intro i j
  obtain ⟨p, hp⟩ := hS i j
  simp_rw [hp]
  exact Expression.polynomial (fun l => Expression.proj (Sum.inl l)) p

private theorem fixed_test (hD : Entries D) (hS : Entries S) :
    Test {x | S x ∈ fixedSpace (D x)} := by
  simp_rw [mem_fixedSpace]
  have h i : Expression (fun x => EndHodge.pack (S x) i) := hS _ _
  exact Test.tuple_eq (fun i => Expression.sum fun j => (hD i j).mul (h j)) h

/-- Replace the inverse of S by a free variable T until imposing ST = 1. -/
private def filtration (S T : Mat r) := ((lowerCoordinates a 1).comp (sandwich T S)).ker

private theorem filtration_eq (S : Mat r) (hS : S.det ≠ 0) :
    filtration a S S⁻¹ = parabolicSpace a S := by
  ext X
  change lowerCoordinates a 1 (S⁻¹ * X * S) = 0 ↔ X ∈ parabolic a S
  rw [← lowerCoordinates_eq_zero_iff a S X (isUnit_iff_ne_zero.mpr hS)]
  simp only [lowerCoordinates, LinearMap.coe_mk, AddHom.coe_mk, inv_one, one_mul, mul_one]

private theorem filtration_test (hS : Entries S) (hT : Entries T) :
    MembershipTest (fun x => filtration a (S x) (T x)) := by
  let X (z : I ⊕ (Fin r × Fin r) → ℂ) : Mat r := fun i j => z (.inr (i,j))
  have hx : Entries X := fun _ _ => Expression.proj _
  have h := (hT.extend.mul hx).mul hS.extend
  change Test {z | lowerCoordinates a 1 (T (z ∘ Sum.inl) * X z * S (z ∘ Sum.inl)) = 0}
  simp only [lowerCoordinates, LinearMap.coe_mk, AddHom.coe_mk, inv_one, one_mul, mul_one]
  exact Test.tuple_eq (fun ij => h _ _) (fun _ => Expression.const 0)

private abbrev Rect (a : Fin r → ℤ) (m : ℕ) := Matrix (Fin m) (Fin (FlagLine.size a)) ℂ

private theorem frame_test [Finite I] {w : (I → ℂ) → Vec m} {R : (I → ℂ) → Rect a m}
    {c : (I → ℂ) → ℂ} (hw : ∀ i, Expression (fun x => w x i))
    (hD : Entries D) (hR : ∀ i j, Expression (fun x => R x i j))
    (hS : Entries S) (hT : Entries T) (hc : Expression c) :
    Test {x | S x * T x = 1 ∧ grade weight a (S x) ∈ fixedSpace (D x) ∧
      Filtered.rank (parabolicSpace a (S x)) (fixedSpace (D x)) ≤ q ∧
      w x = c x • (R x).mulVec (FlagLine.generator a (S x))} := by
  let A := diagonal (fun j => ((2 * a j - weight : ℤ) : ℂ))
  have hA : Entries (fun _ : I → ℂ => A) := fun _ _ => Expression.const _
  have hu : Test {x | S x * T x = 1} :=
    Test.matrix_eq (hS.mul hT) (fun _ _ => Expression.const _)
  have hg := fixed_test hD ((hS.mul hA).mul hT)
  have hm : MembershipTest (fun x => fixedSpace (D x)) :=
    fixed_test hD.extend (fun _ _ => Expression.proj _)
  have hr := Test.filtered_rank hm (filtration_test a hS hT) q
  have hl j : Expression (fun x => FlagLine.generator a (S x) j) := by
    obtain ⟨p, hp⟩ := FlagLine.generator_polynomial a j
    simp_rw [hp]
    exact Expression.polynomial (fun ij : Fin r × Fin r => hS ij.1 ij.2) p
  have hw' : Test {x | w x = c x • (R x).mulVec (FlagLine.generator a (S x))} :=
    Test.tuple_eq hw (fun i => hc.mul (Expression.sum fun j => (hR i j).mul (hl j)))
  refine (hu.inter (hg.inter (hr.inter hw'))).equiv fun x => ?_
  apply and_congr_right
  intro hx
  change S x * T x = 1 at hx
  have he : (S x)⁻¹ = T x := inv_eq_right_inv hx
  change (_ ∈ fixedSpace _ ∧ Filtered.rank (filtration a (S x) (T x)) _ ≤ q ∧ _) ↔ _
  rw [← he, filtration_eq a _ (det_ne_zero_of_right_inverse hx)]
  rfl

private abbrev Inputs (a : Fin r → ℤ) (m : ℕ) :=
  Fin m ⊕ (Fin (r*r) × Fin (r*r)) ⊕ (Fin m × Fin (FlagLine.size a))

private def encode (w : Vec m) (D : Mat (r*r)) (R : Rect a m) : Inputs a m → ℂ :=
  Sum.elim w (Sum.elim (fun ij => D ij.1 ij.2) (fun ij => R ij.1 ij.2))

private theorem projected_test :
    ∃ V : Set (Inputs a m → ℂ), Test V ∧ ∀ w D R, encode a w D R ∈ V ↔
      ∃ S : Mat r, S.det ≠ 0 ∧ grade weight a S ∈ fixedSpace D ∧
        Filtered.rank (parabolicSpace a S) (fixedSpace D) ≤ q ∧
        ∃ c : ℂ, w = c • R.mulVec (FlagLine.generator a S) := by
  let J := (Fin r × Fin r) ⊕ (Fin r × Fin r) ⊕ Unit
  let S (y : J → ℂ) : Mat r := fun i j => y (.inl (i,j))
  let T (y : J → ℂ) : Mat r := fun i j => y (.inr (.inl (i,j)))
  let D (x : Inputs a m → ℂ) : Mat (r*r) := fun i j => x (.inr (.inl (i,j)))
  let R (x : Inputs a m → ℂ) : Rect a m := fun i j => x (.inr (.inr (i,j)))
  let V := {x | ∃ y, S y * T y = 1 ∧ grade weight a (S y) ∈ fixedSpace (D x) ∧
    Filtered.rank (parabolicSpace a (S y)) (fixedSpace (D x)) ≤ q ∧
    x ∘ Sum.inl = y (.inr (.inr ())) • (R x).mulVec (FlagLine.generator a (S y))}
  have hv : Test V := by
    apply Test.for_some
    exact frame_test a weight q (fun _ => Expression.proj _) (fun _ _ => Expression.proj _)
      (fun _ _ => Expression.proj _) (fun _ _ => Expression.proj _)
      (fun _ _ => Expression.proj _) (Expression.proj _)
  refine ⟨V, hv, fun w d u => ?_⟩
  constructor
  · rintro ⟨y, hy, hg, hr, he⟩
    exact ⟨S y, det_ne_zero_of_right_inverse hy, hg, hr, _, he⟩
  rintro ⟨s, hs, hg, hr, c, he⟩
  let y : J → ℂ := Sum.elim (fun ij => s ij.1 ij.2)
    (Sum.elim (fun ij => s⁻¹ ij.1 ij.2) (fun _ => c))
  exact ⟨y, s.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hs), hg, hr, he⟩

private theorem scalar_closed {u : B.X → I → ℂ} (hu : ∀ i, Scalar B (fun x => u x i))
    (p : Poly I) : IsClosed {x | MvPolynomial.eval (u x) p = 0} := by
  have hs : Scalar B (fun x => MvPolynomial.eval (u x) p) := by
    induction p using MvPolynomial.induction_on with
    | C c => simpa using Scalar.const B c
    | add p q hp hq => simpa only [map_add] using hp.add hq
    | mul_X p i hp => simpa using hp.mul (hu i)
  have h : IsClosed {x | (fun _ : Fin 1 => MvPolynomial.eval (u x) p) = (0 : Vec 1)} :=
    ScalarVec.closed_eq (fun _ => hs) (fun _ => Scalar.const B 0)
  simpa [funext_iff] using h

end OrbitTest

open OrbitTest
variable {a weight q} {w : B.X → Vec m} {D : B.X → Mat (r*r)}
  {R : B.X → Matrix (Fin m) (Fin (FlagLine.size a)) ℂ}
  (hw : ScalarVec B w) (hD : RegularMatrix B D) (hR : ∀ i j, Scalar B (fun x => R x i j))

include hw hD hR

private theorem incidence_pieces :
    ∃ (I : Type) (_ : Finite I) (C O : I → Set B.X),
      (∀ i, IsClosed (C i)) ∧ (∀ i, IsOpen (O i)) ∧
      orbitIncidence (B := B) a weight q w D R = ⋃ i, C i ∩ O i := by
  obtain ⟨V, hV, hv⟩ := projected_test (m := m) a weight q
  obtain ⟨F, hF⟩ := hV.basic
  let u := fun x => encode a (w x) (D x) (R x)
  have hu : ∀ i, Scalar B (fun x => u x i) := by
    rintro (i | ⟨i,j⟩ | ⟨i,j⟩)
    · exact hw i
    · exact hD i j
    · exact hR i j
  let Z := fun p => {x | MvPolynomial.eval (u x) p = 0}
  refine ⟨↥F, inferInstance, fun i => ⋂ j, Z (i.val.g j), fun i => (Z i.val.f)ᶜ,
    fun i => isClosed_iInter fun j => scalar_closed hu _, fun i => (scalar_closed hu _).isOpen_compl, ?_⟩
  ext x
  rw [mem_iUnion]
  change (∃ S : Mat r, S.det ≠ 0 ∧ _) ↔ _
  rw [← hv, hF]
  simp only [mem_inter_iff, mem_iInter, mem_compl_iff, Z, mem_setOf_eq, Subtype.exists,
    exists_prop, u, ne_eq]

/-- Both the fixed space and its intersection with the parabolic may change
dimension. The matrix D need not be idempotent. -/
theorem constructible_orbitIncidence :
    IsConstructible (orbitIncidence (B := B) a weight q w D R) := by
  letI := B.M.noetherian
  obtain ⟨I, hI, C, O, hc, ho, he⟩ := incidence_pieces (weight := weight) (q := q) hw hD hR
  letI := hI
  have h {U : Set B.X} (hU : IsOpen U) : IsConstructible U :=
    IsRetrocompact.isConstructible hU (fun _ _ _ => TopologicalSpace.NoetherianSpace.isCompact _)
  rw [he]
  exact IsConstructible.iUnion fun i => (h (hc i).isOpen_compl).of_compl.inter (h (ho i))

/-- If an irreducible input meets the incidence locus densely, every point
of some nonempty relative Zariski open admits a witness. -/
theorem open_in_orbitIncidence {Y : Subvariety B.X}
    (hd : (Y : Set B.X) ⊆ closure ((Y : Set B.X) ∩ orbitIncidence (B := B) a weight q w D R)) :
    ∃ U : Set B.X, IsOpen U ∧ ((Y : Set B.X) ∩ U).Nonempty ∧
      (Y : Set B.X) ∩ U ⊆ orbitIncidence (B := B) a weight q w D R := by
  obtain ⟨I, hI, C, O, hc, ho, he⟩ := incidence_pieces (weight := weight) (q := q) hw hD hR
  letI := hI
  rw [he, inter_iUnion, closure_iUnion_of_finite] at hd
  obtain ⟨i, hi⟩ := Cover.one_member Y.isIrreducible (fun i => closure ((Y : Set B.X) ∩ (C i ∩ O i)))
    (fun _ => isClosed_closure) (fun _ hx => mem_iUnion.mp (hd hx))
  have hn := closure_nonempty_iff.mp (Y.isIrreducible.1.mono hi)
  refine ⟨O i, ho i, hn.mono (fun _ hx => ⟨hx.1, hx.2.2⟩), fun x hx => ?_⟩
  rw [he]
  exact mem_iUnion.mpr ⟨i, closure_minimal (fun _ hy => hy.2.1) (hc i) (hi hx.1), hx.2⟩

end
end ZilberPink.Coordinates.HorizontalDimension
