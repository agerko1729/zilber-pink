import ZilberPink.AAIDyadic
import ZilberPink.AAIPi
import ZilberPink.ABGDigits
import ZilberPink.ACGAgreement
import ZilberPink.ACNDyadic
import ZilberPink.ACNIndex
import ZilberPink.ACNPeriodic
import ZilberPink.ACNVector
import ZilberPink.AZClosure
import ZilberPink.ArithmeticTransport.IntegralExtension

/-!
# Generic Hodge lines and principal level four

A common period on a tensor persists on the Zariski closure of
geometric monodromy. At dyadic level four a periodic vector is
fixed. Full monodromy Lie algebra gives the converse for the
generic frame of the whole base.
-/

/-!
## Periodic vectors over the dyadic integers

As for integral principal congruence, an odd geometric sum is
nonsingular mod 2. A two-term sum is twice such a matrix
-/

namespace ZilberPink.PrincipalLevel

noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "R" => ℤ_[2]

private def reduce (n : ℕ) : Matrix ι ι R →+* Matrix ι ι (ZMod (2^n)) :=
  (PadicInt.toZModPow n).mapMatrix

private def geomTwo (A : Matrix ι ι R) (n : ℕ) := ∑ j ∈ Finset.range n, A^j

private theorem det_ne {A : Matrix ι ι R} (h : reduce 1 A = 1) : A.det ≠ 0 := by
  have he := congrArg Matrix.det h
  rw [reduce,← RingHom.map_det, Matrix.det_one] at he
  intro hz
  rw [hz, map_zero] at he
  exact (zero_ne_one : (0:ZMod 2) ≠ 1) he

private theorem sums_det_ne {A : Matrix ι ι R} (h : reduce 2 A = 1) {n : ℕ} (hn : ¬ 2 ∣ n ∨ n = 2) :
    (geomTwo A n).det ≠ 0 := by
  have he : reduce 2 (A-1) = 0 := by rw [map_sub, h, map_one, sub_self]
  have hd (i j : ι) : (4 : R) ∣ (A-1) i j := by
    rw [show (4 : R) = 2^2 by norm_num,← DyadicOrbit.digit_eq_zero]
    exact congrFun (congrFun he i) j
  choose B hB using hd
  let C : Matrix ι ι R := B
  have hx : A = 1 + (4 : R) • C := sub_eq_iff_eq_add'.mp (Matrix.ext hB)
  have ha (D : Matrix ι ι R) : reduce 1 (1 + (2 : R) • D) = 1 := by
    have ho : reduce 1 ((2 : R) • D) = 0 := by
      ext i j
      exact (DyadicOrbit.digit_eq_zero 1 _).mpr ⟨D i j, by simp⟩
    rw [map_add, map_one, ho, add_zero]
  rcases hn with hn|rfl
  · apply det_ne
    have hA : reduce 1 A = 1 := by
      rw [hx, show (4:R) = 2 * 2 by norm_num, mul_smul]
      exact ha _
    have ho : (n : ZMod (2^1)) = 1 := by
      change (n : ZMod 2) = 1
      obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp (fun ht => hn (even_iff_two_dvd.mp ht))
      rw [hk, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, show (2:ZMod 2) = 0 by decide, zero_mul, zero_add, Nat.cast_one]
    simp only [geomTwo, map_sum, map_pow, hA, one_pow, Finset.sum_const, Finset.card_range,
      ← Nat.cast_smul_eq_nsmul (ZMod (2^1)), ho, one_smul]
  have hs : geomTwo A 2 = (2 : R) • (1 + (2 : R) • C) := by
    simp only [geomTwo, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one, zero_add, hx]
    rw [smul_add,← mul_smul, show (2:R)*2=4 by norm_num, two_smul, add_assoc]
  rw [hs, Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ two_ne_zero) (det_ne (ha _))

variable {K : Type} [Field K] (f : R →+* K) (hi : Function.Injective f)
    {A : Matrix ι ι R} {v : ι → K} {n : ℕ}

include hi in
private theorem fix_sum (h : (geomTwo A n).det ≠ 0) (hv : (f.mapMatrix (A^n)).mulVec v = v) :
    (f.mapMatrix A).mulVec v = v := by
  have hu : IsUnit (f.mapMatrix (geomTwo A n)).det := by
    rw [← RingHom.map_det, isUnit_iff_ne_zero]
    exact (map_ne_zero_iff f hi).mpr h
  have he : (f.mapMatrix (A-1)).mulVec v = 0 := by
    have ht : geomTwo A n * (A-1) = A^n-1 := geom_sum_mul A n
    apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hu)
    rw [Matrix.mulVec_mulVec,← map_mul, ht, map_sub, map_one, Matrix.sub_mulVec, Matrix.one_mulVec, hv,
      sub_self, Matrix.mulVec_zero]
  rwa [map_sub, map_one, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at he

include hi in
theorem fixed_dyadic (h : A.map (PadicInt.toZModPow 2) = 1)
    (hn : 0 < n) (hv : (f.mapMatrix (A^n)).mulVec v = v) : (f.mapMatrix A).mulVec v = v := by
  change reduce 2 A = 1 at h
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : 2 ∣ n
    · refine ih (n/2) (by omega) (by omega) ?_
      apply fix_sum f hi (sums_det_ne (by rw [map_pow, h, one_pow]) (Or.inr rfl))
      rwa [← pow_mul, Nat.div_mul_cancel he]
    · exact fix_sum f hi (sums_det_ne h (Or.inl he)) hv

end
end ZilberPink.PrincipalLevel

/-!
## A common period on an integral tensor is a polynomial relation
-/

namespace ZilberPink.Coordinates.Tensor

open Arithmetic Set PrincipalLevel
noncomputable section

variable {r : ℕ} {K L : Type} [CommRing K] [CommRing L] (f : K →+* L)

theorem tensorOver_map (m k : ℕ) (A : Arithmetic.Square K r) :
    f.mapMatrix (tensorOver m k A) = tensorOver m k (f.mapMatrix A) := by
  ext i j
  change f (tensorOver m k A i j) = _
  unfold tensorOver
  rw [map_prod]
  refine Finset.prod_congr rfl fun t _ => ?_
  split_ifs
  · rw [map_prod]
    refine Finset.prod_congr rfl fun s _ => ?_
    generalize (i t).1 s = a
    generalize (j t).1 s = b
    cases a <;> cases b
    · exact map_one f
    · exact map_zero f
    · exact map_zero f
    · rfl
  · exact map_zero f

theorem tensorOver_four (m k : ℕ) {A : Arithmetic.Square ℤ_[2] r} (h : A.map (PadicInt.toZModPow 2) = 1) :
    (tensorOver m k A).map (PadicInt.toZModPow 2) = 1 := by
  let F := PadicInt.toZModPow (p := 2) 2
  change F.mapMatrix (tensorOver m k A) = 1
  rw [tensorOver_map, show F.mapMatrix A = 1 from h,
    ← map_one (cast (ZMod (2^2)) (ι := Fin r)),← tensorOver_cast, tensorOver_one]
  exact RingHom.map_one _

variable {m k : ℕ} (v : Word r m k → ℤ) (n : ℕ)

def periodError (A : Arithmetic.Square K r) (i : Word r m k) :=
  ((tensorOver m k A)^n).mulVec (integralLift v K) i - (v i : K)

theorem periodError_map (A : Arithmetic.Square K r) (i : Word r m k) :
    f (periodError v n A i) = periodError v n (f.mapMatrix A) i := by
  unfold periodError
  rw [map_sub, map_intCast, f.map_mulVec]
  change (f.mapMatrix ((tensorOver m k A)^n)).mulVec (f ∘ integralLift v K) i - _ = _
  rw [RingHom.map_pow, tensorOver_map, show f ∘ integralLift v K = integralLift v L from funext fun j => map_intCast f (v j)]

private theorem periodError_poly (i : Word r m k) :
    ∃ p : MvPolynomial (Fin (r*r)) ℚ_[2], ∀ A : Arithmetic.Square ℚ_[2] r,
      MvPolynomial.eval (entries A) p = periodError v n A i := by
  let T : Arithmetic.Square (MvPolynomial (Fin (r*r)) ℚ_[2]) r := fun a b => MvPolynomial.X (finProdFinEquiv (a, b))
  refine ⟨periodError v n T i, fun A => ?_⟩
  let F := MvPolynomial.eval (entries A)
  have he : F.mapMatrix T = A := by
    ext a b
    change MvPolynomial.eval _ (MvPolynomial.X _) = _
    rw [MvPolynomial.eval_X, entries, Equiv.symm_apply_apply]
  exact (periodError_map F v n T i).trans (congrArg (fun U => periodError v n U i) he)

theorem periodError_closure {Γ : Type} [Group Γ] (T : Γ →* Arithmetic.Square ℤ r) (hv : ∀ g i, periodError v n (T g) i = 0)
    {A : Arithmetic.Square ℚ_[2] r} (hA : InClosure ℚ_[2] (range (Trace.dyadic T)) A) (i : Word r m k) :
    periodError v n A i = 0 := by
  obtain ⟨p, hp⟩ := periodError_poly v n i
  rw [← hp]
  refine inClosure_iff_entries.mp hA p ?_
  have hc : Continuous (fun B : Arithmetic.Square ℚ_[2] r => MvPolynomial.eval (entries B) p) :=
    (p.continuous_eval).comp (continuous_pi fun _ => continuous_id.matrix_elem _ _)
  rw [Trace.range_dyadic]
  refine closure_minimal ?_ (isClosed_eq hc continuous_const)
  rintro _ ⟨g, rfl⟩
  change MvPolynomial.eval _ p = 0
  rw [hp]
  exact (periodError_map (Int.castRingHom ℚ_[2]) v n (T g) i).symm.trans (by rw [hv, map_zero])

end
end ZilberPink.Coordinates.Tensor

/-!
## Principal arithmetic matrices in the generic group

A fixed power of every geometric loop lies at integral level four.
It fixes each integral generic Hodge detector. This period persists
on the affine Zariski closure, where dyadic level four removes it
-/

namespace ZilberPink.Coordinates.Variation

open Tensor Arithmetic Set PrincipalLevel DyadicOrbit.MatrixRows
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (hs : M.Smooth) (x : X) {G : Set (Mat r)} (D : LineDetector G)

include hs in
private theorem detector_period (h : V.genericGroup x ⊆ G) (v : Word r D.m D.k → ℤ)
    (hv : integralLift v ℂ = D.v) :
    ∃ N : ℕ, 0 < N ∧ ∀ a i, periodError v N (V.integerPiMatrices x a) i = 0 := by
  let T := V.integerPiMatrices x
  let H := integralKernel T 4
  haveI : H.Normal := by unfold H integralKernel; infer_instance
  refine ⟨H.index,(index_integralKernel T 4).1, fun a i => ?_⟩
  have hl := (mem_integralKernel T 4 _).mp (H.pow_index_mem a)
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective (a^H.index).toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = a^H.index at hγ
  have he : cast ℂ (T (a^H.index)) = (V.transportChange γ).l := by
    rw [← hγ]
    exact V.integerPiMatrices_cast _ _
  have hp : (V.transportChange γ).Principal 4 := ⟨_, he, hl⟩
  have hu := D.fixed_of_principal (h (V.principal_monodromy hs ⟨γ, rfl⟩ (Or.inr rfl) hp))
    (V.transportChange_integral γ) (Or.inr rfl) hp
  rw [← he, map_pow, map_pow, rho_pow,← tensorOver_complex,← hv] at hu
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_zero]
  exact (periodError_map (Int.castRingHom ℂ) v H.index (T a) i).trans (sub_eq_zero.mpr (congrFun hu i))

variable {Γ : Type} [Group Γ] (τ : Γ →* Matrix (Fin r) (Fin r) ℤ_[2])

include hs in
theorem stable_at_level (h : V.genericGroup x ⊆ G)
    (hz : ∀ g, InClosure ℚ_[2] (range (V.dyadicPi x)) ((τ g).map (algebraMap ℤ_[2] ℚ_[2]))) :
    D.IsStable (τ.comp (levelFour τ).subtype) := by
  choose v hv using D.integral
  have he : integralLift v ℂ = D.v := funext hv
  obtain ⟨N, hN, hv⟩ := V.detector_period hs x D h v he
  obtain ⟨f⟩ := padic_complex_embedding 2
  let σ := τ.comp (levelFour τ).subtype
  apply (D.isStable_iff σ f).mpr
  rintro _ ⟨g, rfl⟩
  let A := τ g.val
  have hp (i) : periodError v N ((onIntegers f).mapMatrix A) i = 0 := by
    have hx := periodError_closure v N (V.integerPiMatrices x) hv (hz g.val) i
    exact (periodError_map f v N (A.map (algebraMap ℤ_[2] ℚ_[2])) i).symm.trans (by rw [hx, map_zero])
  have hf : ((onIntegers f).mapMatrix (tensorOver D.m D.k A ^ N)).mulVec D.v = D.v := by
    rw [RingHom.map_pow, tensorOver_map,← he]
    exact funext fun i => sub_eq_zero.mp (hp i)
  have hl := tensorOver_four D.m D.k ((mem_levelFour τ g.val).mp g.property)
  have hh := fixed_dyadic (onIntegers f) (onIntegers_injective f) hl hN hf
  rw [tensorOver_map, tensorOver_complex] at hh
  have hd := ((Matrix.isUnit_iff_isUnit_det _).mp ((inComplex σ f).toHomUnits g).isUnit).ne_zero
  exact (D.detects _).mpr ⟨hd, 1, one_ne_zero, hh.trans (one_smul ℂ D.v).symm⟩

end
end ZilberPink.Coordinates.Variation

/-!
## Generic tensor-line comparison for the whole smooth base

This compares with the full principal subgroup, which contains
principal geometric loops. It does not compare with a section alone
-/

namespace ZilberPink.Coordinates

open Tensor Arithmetic Set PrincipalLevel DyadicOrbit.MatrixRows
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {hs : M.Smooth} {x : X} {G : Set (Mat r)}

namespace Variation.FullMonodromyLie

variable (h : V.FullMonodromyLie hs x) {Γ : Type} [Group Γ] (τ : Γ →* Matrix (Fin r) (Fin r) ℤ_[2])

include h in
theorem generic_le_of_stable (he : ∀ a, ∃ g, τ g = cast ℤ_[2] (V.integerPiMatrices x a))
    (D : LineDetector G) (hd : D.IsStable (τ.comp (levelFour τ).subtype)) : V.genericGroup x ⊆ G := by
  obtain ⟨f⟩ := padic_complex_embedding 2
  have ht := (D.isStable_iff _ f).mp hd
  obtain ⟨T, hT⟩ := V.exists_integral_monodromy_matrices x
  let L := integralKernel T 4
  let J := L.map (V.monodromyGroup x).subtype
  have hj : J.relIndex (V.monodromyGroup x) ≠ 0 := by
    change ((L.map _).comap (V.monodromyGroup x).subtype).index ≠ 0
    rw [Subgroup.comap_map_eq_self_of_injective (V.monodromyGroup x).subtype_injective]
    exact (index_integralKernel T 4).1.ne'
  refine (h.generic_le_finite hj).trans (matrixClosure_le J D.rational ?_)
  rintro _ ⟨t, hg, rfl⟩
  obtain ⟨a, ha⟩ := (V.integerPiMatrices_range x T hT).symm.subset (mem_range_self t)
  obtain ⟨g, hg'⟩ := he a
  rw [ha] at hg'
  have hl : g ∈ levelFour τ := by
    rw [mem_levelFour, hg']
    have hh : (cast ℤ_[2] (T t)).map (PadicInt.toZModPow 2) = cast (ZMod 4) (T t) :=
      Matrix.ext fun i j => map_intCast (PadicInt.toZModPow (p := 2) 2) (T t i j)
    exact hh.trans ((mem_integralKernel T 4 _).mp hg)
  refine ht ⟨⟨g, hl⟩, ?_⟩
  change (τ g).map (onIntegers f) = t.val.l
  rw [hg',← hT]
  exact Matrix.ext fun i j => map_intCast (onIntegers f) (T t i j)

end Variation.FullMonodromyLie

namespace CurveAction.IntegralExtension

variable {B : Type} [Group B] [TopologicalSpace B] {α : B →* MulAut (M.LoopCompletion x)}
    (S : IntegralExtension α (V.dyadicPi x))

abbrev four := levelFour S.τ
abbrev atFour := S.τ.comp S.four.subtype

theorem stable_iff_generic (h : V.FullMonodromyLie hs x) (D : LineDetector G) :
    D.IsStable S.atFour ↔ V.genericGroup x ⊆ G := by
  refine ⟨h.generic_le_of_stable S.τ ?_ D, fun hd => V.stable_at_level hs x D S.τ hd S.image⟩
  intro a
  refine ⟨fibreIn α S.base (Trace.eta _ a), ?_⟩
  have he := (S.restricts (Trace.eta _ a)).trans (Trace.dyadic_eta (V.integerPiMatrices x) a)
  ext i j
  exact Subtype.ext ((congrFun (congrFun he i) j).trans
    (map_intCast (algebraMap ℤ_[2] ℚ_[2]) (V.integerPiMatrices x a i j)).symm)

theorem level_comparison (h : V.FullMonodromyLie hs x) (s : V.GenericMark x (whole X))
    (γ : Path (M.point s.x) (M.point x)) (he : s.e = V.transportChange γ) (d : ℕ) :
    LineComparison S.atFour V.weight V.label s.frame d := by
  have hg : s.group = V.genericGroup x := by
    rw [← s.group_image, he,← V.genericGroup_eq_transport hs s.generic γ]
  have hh (G : Set (Mat r)) (D : LineDetector G) :
      D.IsStable S.atFour ↔ D.IsHodge V.weight V.label s.frame := by
    rw [S.stable_iff_generic h D, D.isHodge_iff s.polarized,← hg]
    rfl
  exact ⟨fun G D _ _ => (hh G D).mpr, fun G D _ _ => (hh G D).mp⟩

end CurveAction.IntegralExtension
end
end ZilberPink.Coordinates
