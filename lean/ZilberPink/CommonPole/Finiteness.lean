import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.Polynomial.ScaleRoots
import Mathlib.RingTheory.Polynomial.Tower
import ZilberPink.CommonPole.Galois
import ZilberPink.CommonPole.Monodromy
import ZilberPink.CommonPole.Ramification
import ZilberPink.CommonPole.Singular
import ZilberPink.ModularValuationRealize

/-!
# Determinants, denominators and conjugates

For integral parameters use the elliptic height bound at the larger
determinant. Otherwise apply the ramification estimate to both pairs
at a pole of the parameter. In either case the cusp bound controls
all conjugates of the parameter.
-/

namespace ZilberPink.IncidenceCount

open Legendre CM ModularValuation IsogenyHeight Polynomial
noncomputable section

variable {n : ℕ} {den : ℤ} {P Q R S : WeightedPoly n}

def smallMatches (den : ℤ) (P Q : WeightedPoly n) (B : ℕ) : Set ℂ :=
  {t | ∃ N, 0 < N ∧ N ≤ B ∧ Correspondence N (P.value den t) (Q.value den t)}

theorem finite_smallMatches (hden : den ≠ 0) (hne : P ≠ Q) (B : ℕ) :
    (smallMatches den P Q B).Finite := by
  apply ((Set.finite_Ioc 0 B).biUnion (fun N hN => finite_weighted_fixed hden hne hN.1)).subset
  rintro t ⟨N,hn,hle,h⟩
  exact Set.mem_iUnion₂.mpr ⟨N,⟨hn,hle⟩,h⟩

def pairSources (den : ℤ) (P Q R S : WeightedPoly n) : Set ℂ :=
  {t | t ∉ smallMatches den P Q (P.m*Q.m) ∧ t ∉ smallMatches den R S (R.m*S.m) ∧
    relatedJ (P.value den t) (Q.value den t) ∧ relatedJ (R.value den t) (S.value den t)}

private theorem minimum_bound (hden : den ≠ 0) (P Q : WeightedPoly n) (F : ℝ) :
    ∃ (K : ℝ) (j : ℕ), 0 < K ∧ ∀ {t : ℂ} {N : ℕ},
      0 < N → Correspondence N (P.value den t) (Q.value den t) →
      (∀ M, 0 < M → Correspondence M (P.value den t) (Q.value den t) → N ≤ M) →
      IsIntegral ℤ t → (∀ σ : ℂ ≃+* ℂ, ‖σ t‖ ≤ F*((N:ℝ)+1)^2) →
      (N:ℝ) ≤ K*((minpoly ℚ t).natDegree:ℝ)^j := by
  let A := max 2 F
  have hA : 2 ≤ A := le_max_left ..
  obtain ⟨C,j,hC,h⟩ := integral_weighted_index hden P Q
  obtain ⟨K,hK,habs⟩ := absorb_translate_log A C hA j
  refine ⟨K,2*j,by linarith,?_⟩
  intro t N hN he hm ht hg
  have hp : (1:ℝ) ≤ N := Nat.one_le_cast.mpr hN
  have hs : 2 ≤ A*((N:ℝ)+1)^2 :=
    hA.trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by linarith)))
  exact habs _ _ hp (h ht hs (fun σ => (hg σ).trans (mul_le_mul_of_nonneg_right (le_max_right ..)
    (sq_nonneg _))) hN he hm)

theorem weighted_bounds (hd : den ≠ 0) (a : P ≠ Q) (b : P ≠ R) (c : P ≠ S) (e : R ≠ S) :
    ∃ (E : ℝ) (k : ℕ), 0 < E ∧ ∀ t ∈ pairSources den P Q R S, ∃ p : ℕ, 0 < p ∧ IsIntegral ℤ ((p:ℂ)*t) ∧
      let Y := E*((minpoly ℚ ((p:ℂ)*t)).natDegree:ℝ)^k
      (p:ℝ) ≤ Y ∧ ∀ σ : ℂ ≃+* ℂ, ‖σ ((p:ℂ)*t)‖ ≤ Y ∧
        (∃ N : ℕ, 0 < N ∧ (N:ℝ) ≤ Y ∧ Correspondence N (P.value den (σ t)) (Q.value den (σ t))) ∧
        (∃ M : ℕ, 0 < M ∧ (M:ℝ) ≤ Y ∧ Correspondence M (R.value den (σ t)) (S.value den (σ t))) := by
  classical
  obtain ⟨F,hF,harch⟩ := weighted_arch hd a b c e
  obtain ⟨A,i,hA,ha⟩ := minimum_bound hd P Q F
  obtain ⟨B,j,hB,hb⟩ := minimum_bound hd R S F
  let L := max (max A B) (max (poleCost P Q : ℝ) (poleCost R S : ℝ))
  have hL : 0 < L := hA.trans_le ((le_max_left ..).trans (le_max_left ..))
  let l := max (max i j) 2
  let m := lossPower P Q
  let Z : ℝ := (P.m*Q.m:ℕ)
  have hz : 1 ≤ Z := Nat.one_le_cast.mpr (Nat.mul_pos P.pos Q.pos)
  refine ⟨4*F*Z^m*L^(m+2),l*(m+2),by positivity,?_⟩
  rintro t ⟨hpq,hrs,hxy,hzw⟩
  let N := Nat.find hxy
  let M := Nat.find hzw
  let T : ℝ := (max N M:ℕ)
  obtain ⟨hN,hn⟩ := Nat.find_spec hxy
  obtain ⟨hM,hm⟩ := Nat.find_spec hzw
  have hn' (q : ℕ) (hq : 0 < q) (h : Correspondence q (P.value den t) (Q.value den t)) : N ≤ q :=
    Nat.find_min' hxy ⟨hq,h⟩
  have hm' (q : ℕ) (hq : 0 < q) (h : Correspondence q (R.value den t) (S.value den t)) : M ≤ q :=
    Nat.find_min' hzw ⟨hq,h⟩
  have hrN : (N:ℝ) ≤ T := Nat.cast_le.mpr (le_max_left ..)
  have hrM : (M:ℝ) ≤ T := Nat.cast_le.mpr (le_max_right ..)
  have hr : 1 ≤ T := (Nat.one_le_cast.mpr hN).trans hrN
  have hnσ (σ : ℂ ≃+* ℂ) : Correspondence N (P.value den (σ t)) (Q.value den (σ t)) := by
    simpa only [weighted_aut] using hn.map hN σ
  have hmσ (σ : ℂ ≃+* ℂ) : Correspondence M (R.value den (σ t)) (S.value den (σ t)) := by
    simpa only [weighted_aut] using hm.map hM σ
  have hg (σ : ℂ ≃+* ℂ) : ‖σ t‖ ≤ F*(T+1)^2 := by
    exact harch N M _ hN hM (hnσ σ) (hmσ σ)
  have hpow (y : ℂ) (hy : IsIntegral ℤ y) : (1:ℝ) ≤ (minpoly ℚ y).natDegree :=
    Nat.one_le_cast.mpr (minpoly.natDegree_pos (hy.tower_top (A:=ℚ)))
  have hpT : 1 ≤ (Z*T)^m := one_le_pow₀ (one_le_mul_of_one_le_of_one_le hz hr)
  obtain ⟨p,hp,hpt,hpr,hbound⟩ : ∃ p : ℕ, 0 < p ∧ IsIntegral ℤ ((p:ℂ)*t) ∧ (p:ℝ) ≤ (Z*T)^m ∧
      T ≤ L*((minpoly ℚ ((p:ℂ)*t)).natDegree:ℝ)^l := by
    by_cases ht : IsIntegral ℤ t
    · refine ⟨1,one_pos,by simpa,by simpa,?_⟩
      simp only [Nat.cast_one,one_mul]
      rcases le_total M N with hf|hf
      · have he : T = (N:ℝ) := by unfold T;rw [max_eq_left hf]
        rw [he] at hg ⊢
        exact (ha hN hn hn' ht hg).trans (mul_le_mul ((le_max_left ..).trans (le_max_left ..))
          (pow_le_pow_right₀ (hpow _ ht) ((le_max_left ..).trans (le_max_left ..))) (by positivity) hL.le)
      have he : T = (M:ℝ) := by unfold T;rw [max_eq_right hf]
      rw [he] at hg ⊢
      exact (hb hM hm hm' ht hg).trans (mul_le_mul ((le_max_right ..).trans (le_max_left ..))
        (pow_le_pow_right₀ (hpow _ ht) ((le_max_right ..).trans (le_max_left ..))) (by positivity) hL.le)
    have hN' : P.m*Q.m < N := lt_of_not_ge fun k => hpq ⟨N,hN,k,hn⟩
    have hM' : R.m*S.m < M := lt_of_not_ge fun k => hrs ⟨M,hM,k,hm⟩
    let p := (P.m*Q.m*N)^m
    have hp : 0 < p := pow_pos (Nat.mul_pos (Nat.mul_pos P.pos Q.pos) hN) _
    have hi : IsIntegral ℤ ((p:ℂ)*t) := weighted_denominator hd hN' hn hn'
    have hp' : (p:ℝ) ≤ (Z*T)^m := by
      rw [show (p:ℝ) = (Z*(N:ℝ))^m by unfold p Z;rw [Nat.cast_pow,Nat.cast_mul]]
      gcongr
    refine ⟨p,hp,hi,hp',?_⟩
    have h₁ := weighted_pole_bound hd hN' hn hn' ht hp hi
    have h₂ := weighted_pole_bound hd hM' hm hm' ht hp hi
    let C := max (poleCost P Q) (poleCost R S)
    have hh : max N M ≤ C*(minpoly ℚ ((p:ℂ)*t)).natDegree^2 :=
      max_le (h₁.trans (Nat.mul_le_mul_right _ (le_max_left ..))) (h₂.trans (Nat.mul_le_mul_right _ (le_max_right ..)))
    have hv : T ≤ (C:ℝ)*((minpoly ℚ ((p:ℂ)*t)).natDegree:ℝ)^2 := by unfold T;exact_mod_cast hh
    exact hv.trans (mul_le_mul (by unfold C;rw [Nat.cast_max];exact le_max_right ..)
      (pow_le_pow_right₀ (hpow _ hi) (le_max_right ..)) (by positivity) hL.le)
  let Y := 4*F*Z^m*L^(m+2)*((minpoly ℚ ((p:ℂ)*t)).natDegree:ℝ)^(l*(m+2))
  have ht : (Z*T)^m*(F*(T+1)^2) ≤ Y := by
    calc
      _ ≤ (Z*T)^m*(F*(2*T)^2) := by gcongr;linarith
      _ = 4*F*Z^m*T^(m+2) := by rw [mul_pow,pow_add];ring
      _ ≤ 4*F*Z^m*(L*((minpoly ℚ ((p:ℂ)*t)).natDegree:ℝ)^l)^(m+2) := by gcongr
      _ = _ := by unfold Y;rw [pow_mul,mul_pow];ring
  have hy : (Z*T)^m ≤ Y := le_trans (le_mul_of_one_le_right (by positivity)
    (one_le_mul_of_one_le_of_one_le hF (one_le_pow₀ (by linarith)))) ht
  have ht' : T ≤ Y := (le_mul_of_one_le_left (by linarith) hz).trans
    ((le_self_pow₀ (one_le_mul_of_one_le_of_one_le hz hr) (lossPower_pos P Q).ne').trans hy)
  refine ⟨p,hp,hpt,hpr.trans hy,fun σ => ⟨?_,⟨N,hN,hrN.trans ht',hnσ σ⟩,⟨M,hM,hrM.trans ht',hmσ σ⟩⟩⟩
  rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast]
  exact (mul_le_mul hpr (hg σ) (norm_nonneg _) (by positivity)).trans ht

end
end ZilberPink.IncidenceCount

/-! The analytic inputs for counting simultaneous modular correspondences. -/

namespace ZilberPink.IncidenceCount

open Legendre ModularValuation Filter Polynomial
open scoped Topology
noncomputable section

variable {k n : ℕ}

def polynomials (den : ℤ) (a : Fin k → WeightedPoly n) (i : Fin k) : Polynomial ℂ :=
  (a i).mapped den

def functions (den : ℤ) (a : Fin k → WeightedPoly n) (i : Fin k) (t : ℂ) := (a i).value den t

@[simp] theorem eval_polynomials (den : ℤ) (a : Fin k → WeightedPoly n) (i : Fin k) (t : ℂ) :
    (polynomials den a i).eval t = (a i).value den t := WeightedPoly.eval_mapped _ _ _

theorem polynomial_family {den : ℤ} (hden : den ≠ 0) {a : Fin k → WeightedPoly n} (ha : Function.Injective a) :
    ModularFamily (functions den a) := by
  refine ⟨fun i x => (PeriodCharts.analytic_poly (a i).p x).div_const,?_,fun i => (a i).p.natDegree,?_⟩
  · intro f x τ p hf hn hz he
    exact PeriodCharts.relation_germ hden ha hf hn hz he
  intro i
  let P := a i
  have he : P.p.natDegree = P.p.natDegree-1+1 := (Nat.sub_add_cancel P.degree_pos).symm
  let D := den^P.m
  have hn : D ≠ 0 := pow_ne_zero _ hden
  obtain ⟨u,hu,hu₀,hJ⟩ := CM.Node.rational_cusp
  obtain ⟨B,hB⟩ := polynomial_jet hn hu hu₀ P.monic he
  refine ⟨fun r => Complex.log (D:ℂ) + r*B r,analyticAt_const.add (analyticAt_id.mul hB.rational.analytic),?_⟩
  filter_upwards [hB.period hJ P.monic he 1] with r hr z h₀ heq
  apply hr h₀ z
  rw [heq,Complex.exp_add,Complex.exp_log (Int.cast_ne_zero.mpr hn)]
  unfold polyNome
  rw [←he]
  ring

end
end ZilberPink.IncidenceCount

/-!
# A common counting argument for chains and disjoint pairs

The two source slots may agree. We reverse the first correspondence
to take its target as the reference period at infinity.
-/

namespace ZilberPink.IncidenceCount

open Legendre CM ModularValuation Polynomial Set
noncomputable section

variable {n p : ℕ} {a : Fin (p+2) → WeightedPoly n}

theorem finite_ordered {den : ℤ} (hden : den ≠ 0) (src : Fin 2 → Fin p) (ha : Function.Injective a) :
    {t : ℂ | ∀ l : Fin 2, relatedJ ((a ((src l).castAdd 2)).value den t) ((a (Fin.natAdd p l)).value den t)}.Finite := by
  let u (i : Fin 2) := (src i).castAdd 2
  let v (i : Fin 2) := Fin.natAdd p i
  have huv (i j : Fin 2) : u i ≠ v j := by
    intro h
    have he := congrArg Fin.val h
    change (src i).val = p+j.val at he
    have := (src i).isLt
    omega
  have hv : v 0 ≠ v 1 := by
    intro h
    have he := congrArg Fin.val h
    change p+0 = p+1 at he
    omega
  let P := a (v 0)
  let Q := a (u 0)
  let R := a (u 1)
  let S := a (v 1)
  have hpq : P ≠ Q := ha.ne (huv 0 0).symm
  have hrs : R ≠ S := ha.ne (huv 1 1)
  obtain ⟨C,k,hC,hh⟩ := weighted_bounds hden hpq (ha.ne (huv 1 0).symm) (ha.ne hv) hrs
  obtain ⟨d,hD⟩ := bound_scaled_degree src (polynomial_family hden ha) C k
  obtain ⟨B,hB⟩ := exists_nat_gt (C*(d:ℝ)^k)
  have ho : (pairSources den P Q R S).Finite := by
    apply (finite_smallMatches hden hpq B).subset
    intro x hx
    obtain ⟨m,hp,ht,hu,h⟩ := hh x hx
    have hp₀ : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
    have hp₁ : 1 ≤ ‖(m:ℂ)‖ := by rw [norm_natCast];exact Nat.one_le_cast.mpr hp
    let s := (m:ℂ)*x
    let D := (minpoly ℚ s).natDegree
    have hq : D ≤ d := by
      apply hD s m hp₁ (by rw [norm_natCast];exact hu) ht
      intro σ
      obtain ⟨hr,⟨N,hN,hc,hn⟩,hm⟩ := h σ
      have he : σ s/(m:ℂ) = σ x := by
        unfold s
        rw [map_mul,map_natCast,mul_div_cancel_left₀ _ hp₀]
      refine ⟨hr,?_⟩
      rw [he]
      intro j
      fin_cases j
      · exact ⟨N,hN,hc,Node.correspondence_symm hN hn⟩
      exact hm
    obtain ⟨N,hN,hM,he⟩ := (h (RingEquiv.refl ℂ)).2.1
    have ht : (N:ℝ) ≤ B := hM.trans ((show C*(D:ℝ)^k ≤ C*(d:ℝ)^k by gcongr).trans hB.le)
    exact ⟨N,hN,Nat.cast_le.mp ht,he⟩
  let X := smallMatches den P Q (P.m*Q.m)
  let Y := smallMatches den R S (R.m*S.m)
  have hx : X.Finite := finite_smallMatches hden hpq _
  have hy : Y.Finite := finite_smallMatches hden hrs _
  apply (hx.union (hy.union ho)).subset
  intro t ht
  by_cases h₁ : t ∈ X
  · exact Or.inl h₁
  by_cases h₂ : t ∈ Y
  · exact Or.inr (Or.inl h₂)
  obtain ⟨N,hN,h⟩ := ht 0
  exact Or.inr (Or.inr ⟨h₁,h₂,⟨N,hN,Node.correspondence_symm hN h⟩,ht 1⟩)

end
end ZilberPink.IncidenceCount

/-!
# Optimal subvarieties above a common-pole polynomial curve

Two lost classes have a witness on at most four slots. The test
on four slots uses two simultaneous correspondences.
-/

namespace ZilberPink.IncidenceCount

open Legendre Coordinates Factors ModularValuation DisjointCusp TriangleCusp Set Polynomial
noncomputable section

variable {k n : ℕ} {den : ℤ}

structure WeightedTuple (den : ℤ) (a : Fin k → WeightedPoly n) : Prop where
  nonzero : den ≠ 0
  distinct : Function.Injective a

namespace WeightedTuple

variable {a : Fin k → WeightedPoly n} (ha : WeightedTuple den a)
include ha

theorem comp {l : ℕ} {e : Fin l → Fin k} (he : Function.Injective e) :
    WeightedTuple den (a ∘ e) :=
  ⟨ha.nonzero,ha.distinct.comp he⟩

private theorem cm {i j : Fin k} (h : i ≠ j) :
    {t : ℂ | (a i).value den t ∈ Andre.singular ∧ (a j).value den t ∈ Andre.singular}.Finite :=
  finite_weighted_cm ha.nonzero (ha.distinct.ne h)

private theorem mixed {i j l : Fin k} (h : i ≠ j) (g : i ≠ l) (q : j ≠ l) :
    {t : ℂ | (a i).value den t ∈ Andre.singular ∧ relatedJ ((a j).value den t) ((a l).value den t)}.Finite :=
  finite_weighted_mixed ha.nonzero (ha.distinct.ne h) (ha.distinct.ne g) (ha.distinct.ne q)

omit ha

private theorem two {a : Fin 2 → WeightedPoly n} (ha : WeightedTuple den a) : (lossParameters (polynomials den a)).Finite := by
  apply (ha.cm (by decide : (0:Fin 2) ≠ 1)).subset
  rintro t ⟨u,hu,hr⟩
  have hc (i : Fin 2) : (a i).value den t ∈ Andre.singular := by
    rw [Andre.singular_eq]
    refine ⟨u i,?_,by simpa using (hu i).2⟩
    by_contra hn
    have : 0 < (parameterClasses u).ncard := (ncard_pos (toFinite _)).mpr ⟨_,i,hn,rfl⟩
    omega
  exact ⟨hc 0,hc 1⟩

private theorem three {a : Fin 3 → WeightedPoly n} (ha : WeightedTuple den a) : (lossParameters (polynomials den a)).Finite := by
  classical
  have hab (e : Equiv.Perm (Fin 3)) := e.injective.ne (by decide : (0 : Fin 3) ≠ 1)
  have hac (e : Equiv.Perm (Fin 3)) := e.injective.ne (by decide : (0 : Fin 3) ≠ 2)
  have hbc (e : Equiv.Perm (Fin 3)) := e.injective.ne (by decide : (1 : Fin 3) ≠ 2)
  have hf (e : Equiv.Perm (Fin 3)) :=
    ((ha.cm (hab e)).union (ha.cm (hac e))).union (ha.mixed (hab e) (hac e) (hbc e))
  have hg := finite_ordered (p:=1) ha.nonzero (fun _ => 0) ha.distinct
  apply ((finite_iUnion hf).union hg).subset
  rintro t ⟨u,hu,hr⟩
  have hj (i) : jInvariant (u i) = (a i).value den t := by simpa using (hu i).2
  have hc {i} (hi : u i ∈ exceptional) : (a i).value den t ∈ Andre.singular := by
    rw [←hj,Andre.singular_eq]
    exact mem_image_of_mem _ hi
  have hm {i j} (hi : u i ∉ exceptional) (hj' : u j ∉ exceptional) :
      relatedJ ((a i).value den t) ((a j).value den t) := by
    rw [←hj,←hj]
    exact (IsogenyHeight.periodMatch_iff_correspondence (hu i).1 (hu j).1).mp
      ((same_class_iff (periods u) i j).mp ((ncard_le_one (toFinite (parameterClasses u))).mp (by omega)
        _ ⟨i,hi,rfl⟩ _ ⟨j,hj',rfl⟩))
  by_cases h : ∃ i, u i ∈ exceptional
  · obtain ⟨i,hi⟩ := h
    let e := Equiv.swap 0 i
    have h₀ : u (e 0) ∈ exceptional := by simpa [e] using hi
    refine .inl (mem_iUnion.mpr ⟨e,?_⟩)
    by_cases h₁ : u (e 1) ∈ exceptional
    · exact .inl (.inl ⟨hc h₀,hc h₁⟩)
    by_cases h₂ : u (e 2) ∈ exceptional
    · exact .inl (.inr ⟨hc h₀,hc h₂⟩)
    exact .inr ⟨hc h₀,hm h₁ h₂⟩
  exact .inr (fun _ => hm (not_exists.mp h _) (not_exists.mp h _))

private def fourMatches (den : ℤ) (a : Fin 4 → WeightedPoly n) : Set ℂ :=
  {t | relatedJ ((a 0).value den t) ((a 1).value den t) ∧ relatedJ ((a 2).value den t) ((a 3).value den t)}

private theorem four {a : Fin 4 → WeightedPoly n} (ha : WeightedTuple den a) :
    (fourMatches den a).Finite := by
  let e := Equiv.swap (1:Fin 4) 2
  have h := ha.comp e.injective
  apply (finite_ordered (p:=2) h.nonzero id h.distinct).subset
  intro t ht l
  fin_cases l
  · exact ht.1
  exact ht.2

include ha

theorem finite_losses : (lossParameters (polynomials den a)).Finite := by
  by_cases hk : k < 2
  · apply finite_empty.subset
    rintro t ⟨u,_,hr⟩
    omega
  by_cases he : k = 2
  · subst k
    exact two ha
  have hf (e : Fin 3 ↪ Fin k) := three (ha.comp e.injective)
  have hg (e : Fin 4 ↪ Fin k) := four (ha.comp e.injective)
  apply ((finite_iUnion hf).union (finite_iUnion hg)).subset
  rintro t ⟨u,hu,hr⟩
  obtain ⟨E⟩ := exists_array (Fin k)
  obtain ⟨v,hv⟩ := E.pattern.exists_free
  have hv' : (parameterClasses v).ncard = k := hv.rank.trans (Nat.card_fin _)
  have inj {n : ℕ} {e : Fin n → Fin k} (h : Free (v ∘ e)) : Function.Injective e := by
    intro i j hij
    by_contra hn
    apply h.2 i j hn
    change PeriodMatch (v (e i)) (v (e j))
    rw [hij]
    exact Related.refl _
  rcases exists_witness (u:=v) (v:=u) (by omega) (by omega) with ⟨e,h,hl⟩|⟨e,h,hl⟩
  · exact Or.inl (mem_iUnion.mpr ⟨⟨e,inj h⟩,u ∘ e,fun i => hu (e i),by have := hl.rank; omega⟩)
  have hm {i j} (h : PeriodMatch (u i) (u j)) : relatedJ ((a i).value den t) ((a j).value den t) := by
    have ht := (IsogenyHeight.periodMatch_iff_correspondence (hu i).1 (hu j).1).mp h
    rw [(hu i).2,(hu j).2] at ht
    simpa only [eval_polynomials,relatedJ] using ht
  exact Or.inr (mem_iUnion.mpr ⟨⟨e,inj h⟩,hm hl.1,hm hl.2⟩)

end WeightedTuple
end
end ZilberPink.IncidenceCount

namespace ZilberPink.IncidenceCount

open Polynomial
noncomputable section

def rationalCoordinates (d : ℕ) (l : ℚ) : Set (Polynomial ℂ) :=
  {q | ∃ p : Polynomial ℚ, p.natDegree = d ∧ p.leadingCoeff = l ∧ p.map (algebraMap ℚ ℂ) = q}

end
end ZilberPink.IncidenceCount

/-!
# A common denominator and parameter for weighted invariants

If the degree is e m and the leading coefficient is ℓ^m,
scaling the roots by L changes the value by (L^e/ℓ)^m.
-/

namespace ZilberPink.IncidenceCount
open Polynomial Legendre
noncomputable section

def weightedCoordinates (e : ℕ) (l : ℚ) : Set (Polynomial ℂ) :=
  {p | ∃ m : ℕ, 0 < m ∧ p ∈ rationalCoordinates (e*m) (l^m)}

theorem weighted_change {k d : ℕ} {l : ℚ} {f : Fin k → Polynomial ℂ}
    (hl : l ≠ 0) (hi : Function.Injective f) (hf : ∀ i, f i ∈ weightedCoordinates (d+1) l) :
    ∃ (den : ℤ) (L : ℂ) (a : Fin k → WeightedPoly d), den ≠ 0 ∧ L ≠ 0 ∧ Function.Injective a ∧
      ∀ i t, (f i).eval t = (a i).value den (L*t) := by
  choose m hm' p hp hp' he using hf
  let D := fun i => (d+1)*m i
  let q i := p i * C (l^m i)⁻¹
  have hm i : (q i).Monic := by
    have hn : p i ≠ 0 := fun h => pow_ne_zero (m i) hl (by simp [←hp' i,h])
    simpa [q,hp'] using monic_mul_leadingCoeff_inv hn
  have hq i : (q i).natDegree = D i := by
    dsimp only [q,D]
    rw [natDegree_mul_C (inv_ne_zero (pow_ne_zero _ hl)),hp]
  let c : Option (Σ i, Fin (D i)) → ℚ
    | none => l⁻¹
    | some ⟨i,j⟩ => (q i).coeff j
  obtain ⟨N,hN⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) c
  let L : ℤ := N.val
  have hL : L ≠ 0 := nonZeroDivisors.ne_zero N.property
  have hc (i) {n : ℕ} (hn : 0 < n) : ∃ b : ℤ, (b:ℚ) = c i * (L:ℚ)^n := by
    obtain ⟨b,hb⟩ := hN i
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    refine ⟨b*L^m,?_⟩
    change (b:ℚ) = L • c i at hb
    rw [Int.cast_mul,Int.cast_pow,hb,zsmul_eq_mul,pow_succ]
    ring
  obtain ⟨den,hden⟩ := hc none (Nat.succ_pos d)
  have hn : den ≠ 0 := Int.cast_ne_zero.mp (hden.symm ▸ mul_ne_zero (inv_ne_zero hl)
    (pow_ne_zero (d+1) (Int.cast_ne_zero.mpr hL)))
  let r i := (q i).scaleRoots (L:ℚ)
  have hr (i) : r i ∈ lifts (algebraMap ℤ ℚ) := by
    rw [lifts_iff_coeff_lifts]
    intro j
    dsimp only [r]
    rw [coeff_scaleRoots,hq]
    rcases lt_trichotomy j (D i) with hh|hh|hh
    · exact hc (some ⟨i,⟨j,hh⟩⟩) (Nat.sub_pos_of_lt hh)
    · rw [hh,←hq i,(hm i).coeff_natDegree]; exact ⟨1,by simp⟩
    rw [coeff_eq_zero_of_natDegree_lt ((hq i).trans_lt hh),zero_mul]
    exact ⟨0,by simp⟩
  choose a ha ha' ha'' using fun i => lifts_and_natDegree_eq_and_monic (hr i) ((monic_scaleRoots_iff _).mpr (hm i))
  let b (i) : WeightedPoly d :=
    ⟨a i,m i,hm' i,ha'' i,by simp only [ha',r,natDegree_scaleRoots,hq,D]⟩
  have hv (i) (t : ℂ) : (f i).eval t = (b i).value den ((L:ℂ)*t) := by
    have he' : (den:ℂ) = (l:ℂ)⁻¹ * (L:ℂ)^(d+1) := by
      simpa [c] using congrArg (fun x : ℚ => (x:ℂ)) hden
    change _ = modularValue (den^m i) ((L:ℂ)*t) (a i)
    rw [modularValue,eq_div_iff (Int.cast_ne_zero.mpr (pow_ne_zero _ hn)),←he i,eval_map,
      ←aeval_map_algebraMap (A:=ℚ),ha,Int.cast_pow,he']
    have hv := scaleRoots_eval₂_mul (p:=q i) (algebraMap ℚ ℂ) t (L:ℚ)
    rw [hq] at hv
    simp only [map_intCast] at hv
    dsimp only [r]
    rw [aeval_def,hv]
    dsimp only [q,D]
    have hc' : algebraMap ℚ ℂ l = (l:ℂ) := by simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ ℂ) l
    rw [eval₂_mul,eval₂_C,map_inv₀,map_pow,hc',mul_pow,inv_pow,pow_mul]
    ring
  refine ⟨den,L,b,hn,Int.cast_ne_zero.mpr hL,?_,hv⟩
  exact fun i j h => hi (Polynomial.funext fun t => by rw [hv,hv,h])

end
end ZilberPink.IncidenceCount

/-!
# Zilber–Pink for polynomial modular invariants

The varying coordinates have rational coefficients. For fixed d > 0
and ℓ ≠ 0, each has degree d m and leading coefficient ℓ^m for
some m > 0. This includes all tuples of monic rational polynomials
of arbitrary positive degrees, by taking d = ℓ = 1. Repetitions and
constant singular moduli are allowed. The conclusion on an arbitrary
base concerns the union of atypical subvarieties at each arithmetic
level. The parameter need not be a single-valued function on the base.
-/

namespace ZilberPink.IncidenceCount

open Legendre Coordinates Factors ModularValuation TriangleCusp Set Polynomial
noncomputable section

variable {k d : ℕ} {l : ℚ} {f : Fin k → Polynomial ℂ}

/-- For distinct varying invariants, two lost non-CM classes occur
at only finitely many complex parameter values. -/
theorem finite_loss_parameters (hd : 0 < d) (hl : l ≠ 0) (hi : Function.Injective f)
    (hf : ∀ i, f i ∈ weightedCoordinates d l) : (lossParameters f).Finite := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  obtain ⟨den,L,a,hn,hL,hj,h⟩ := weighted_change hl hi hf
  have H : WeightedTuple den a := ⟨hn,hj⟩
  apply (H.finite_losses.image (fun s : ℂ => s/L)).subset
  rintro t ⟨u,hu,hr⟩
  refine ⟨L*t,⟨u,?_,hr⟩,mul_div_cancel_left₀ t hL⟩
  exact fun i => ⟨(hu i).1,by rw [(hu i).2,eval_polynomials,h]⟩

variable (hd : 0 < d) (hl : l ≠ 0)
    (hf : ∀ i, f i ∈ weightedCoordinates d l ∨ f i ∈ C '' Andre.singular)

include hd hl hf

theorem weighted_distinct_losses : FiniteDistinctLosses f :=
  fun _ e hi hc => finite_loss_parameters hd hl hi (fun i => (hf (e i)).resolve_right (hc i))

/-- Closed subsets can be reducible, and the parameterization
need not be injective. -/
theorem weighted_finite_optima {A : Set (power k).X} (hA : IsClosed A)
    (h : A ⊆ polynomialCurve f) : (optima (joint k).V.data.e (inside A)).Finite :=
  (weighted_distinct_losses hd hl hf).finite_optima hA h

theorem weighted_zilberPink {B : ModelObj} {g : B.X → (power k).X}
    (hg : B.M.RegularInCharts (power k).M g) (h : ∀ x, g x ∈ polynomialCurve f) :
    Variation.PullbackZilberPink (A:=B) ((joint k).V.pullback hg) :=
  (weighted_distinct_losses hd hl hf).zilberPink hg h

theorem weighted_system {B : ModelObj} (U : Fin k → UpperCharts B.M)
    (h : ∀ x, ∃ t : ℂ, ∀ i, (U i).jValue x = (f i).eval t) :
    Variation.PullbackZilberPink (A:=B) (system U).V :=
  (weighted_distinct_losses hd hl hf).system U h

omit hd hl hf

/-- Any positive degrees are allowed in a tuple of monic rational polynomials. -/
theorem monic_distinct_losses (q : Fin k → Polynomial ℚ)
    (hm : ∀ i, (q i).Monic) (hp : ∀ i, 0 < (q i).natDegree) :
    FiniteDistinctLosses (fun i => (q i).map (algebraMap ℚ ℂ)) := by
  apply weighted_distinct_losses (d:=1) (l:=1) (by decide) one_ne_zero
  intro i
  left
  exact ⟨(q i).natDegree,hp i,q i,by simp,by simp [(hm i).leadingCoeff],rfl⟩

/-- Equal degree and common leading coefficient correspond to m = 1. -/
theorem rational_distinct_losses (hd : 0 < d) (hl : l ≠ 0)
    (hf : ∀ i, f i ∈ rationalCoordinates d l ∨ f i ∈ C '' Andre.singular) :
    FiniteDistinctLosses f := by
  apply weighted_distinct_losses hd hl
  intro i
  exact (hf i).imp_left fun h => ⟨1,one_pos,by simpa only [mul_one,pow_one] using h⟩

def rationalShifts (a : Fin k → ℚ) (i : Fin k) : Polynomial ℂ := X + C (a i:ℂ)

theorem shifts_distinct_losses (a : Fin k → ℚ) : FiniteDistinctLosses (rationalShifts a) := by
  apply rational_distinct_losses (d:=1) (l:=1) (by decide) one_ne_zero
  intro i
  exact Or.inl ⟨X+C (a i),natDegree_X_add_C _,(monic_X_add_C _).leadingCoeff,by simp [rationalShifts]⟩

theorem shifts_zilberPink (a : Fin k → ℚ) {B : ModelObj} {g : B.X → (power k).X}
    (hg : B.M.RegularInCharts (power k).M g)
    (h : ∀ x, g x ∈ polynomialCurve (rationalShifts a)) :
    Variation.PullbackZilberPink (A:=B) ((joint k).V.pullback hg) :=
  (shifts_distinct_losses a).zilberPink hg h

end
end ZilberPink.IncidenceCount
