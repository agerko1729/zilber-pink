import ZilberPink.AACSmooth
import ZilberPink.ADCRational
import ZilberPink.ChartSpecialization
import ZilberPink.FamilyComparison.PrimitiveElement
import ZilberPink.PeriodRationalCandidates
import ZilberPink.RiemannArithmeticSpecialize
import ZilberPink.RootCovering

/-!
# Carrying complex data around a generic parameter

An invariant constructible condition persists along the simple roots of a monic
polynomial. Every loop class has a representative in the required Zariski open.
-/

namespace ZilberPink.AffineTest
open MvPolynomial Coordinates Filter Set
open private Test.finite_tests from ZilberPink.RiemannArithmeticSpecialize
open scoped Topology

/-- Keep the nonvanishing polynomial from the proof of
`Test.eventually_specializes` so the neighborhood can be taken Zariski open. -/
theorem Test.nonvanishing_specializes {n : ℕ} {S : Set (Fin n → ℂ)} (h : Test S)
    (hs : ∀ σ : ArithmeticAut, ∀ x ∈ S, σ ∘ x ∈ S) {x : Fin n → ℂ} (hx : x ∈ S) :
    ∃ q : Poly (Fin n), eval x q ≠ 0 ∧ ∀ y, eval y q ≠ 0 → Specialization.Specializes x y → y ∈ S := by
  classical
  obtain ⟨F, hF⟩ := Test.finite_tests h
  let D (x : Fin n → ℂ) := F.filter fun p => eval x p ≠ 0
  let m (σ : ArithmeticAut) := (D (σ ∘ x)).card
  have hm : (range m).Finite := (finite_Iic F.card).subset (by
    rintro _ ⟨σ, rfl⟩; exact Finset.card_filter_le _ _)
  obtain ⟨_,⟨σ, rfl⟩, hσ⟩ := exists_max_image (range m) id hm (range_nonempty m)
  let pull (p : Poly (Fin n)) := p.map σ.symm.toRingHom
  have he (y : Fin n → ℂ) (p) : eval (σ ∘ y) p = 0 ↔ eval y (pull p) = 0 := by
    have hd : eval (σ ∘ y) p = σ (eval y (pull p)) :=
      RationalEquations.eval_comp_aut σ.toRingEquiv y p
    rw [hd, map_eq_zero]
  let q := ∏ p ∈ D (σ ∘ x), pull p
  have hq (y) : eval y q ≠ 0 ↔ D (σ ∘ x) ⊆ D (σ ∘ y) := by
    rw [show eval y q = ∏ p ∈ D (σ ∘ x), eval y (pull p) from map_prod _ _ _, Finset.prod_ne_zero_iff]
    exact ⟨fun h p hp => Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hp).1,(he y p).not.mpr (h p hp)⟩,
      fun h p hp => (he y p).not.mp (Finset.mem_filter.mp (h hp)).2⟩
  have hn : eval x q ≠ 0 := (hq x).mpr Finset.Subset.rfl
  refine ⟨q, hn, fun y hy hxy => ?_⟩
  have hv : σ ∘ y ∈ S := by
    refine hF _ (hs σ _ hx) _ fun p hp => ⟨fun ha => ?_, fun hb => ?_⟩
    · have ht : eval y (q * pull p) = 0 := by
        refine Specialization.eval_zero_of_conjugates hxy fun τ => ?_
        rw [map_mul]
        by_cases h₀ : eval (τ ∘ x) q = 0
        · rw [h₀, zero_mul]
        have ee : D (σ ∘ x) = D (σ ∘ (τ ∘ x)) :=
          Finset.eq_of_subset_of_card_le ((hq _).mp h₀) (hσ _ (mem_range_self (τ.trans σ)))
        have h₁ : eval (σ ∘ (τ ∘ x)) p = 0 := by
          by_contra h₂
          have h₃ : p ∈ D (σ ∘ (τ ∘ x)) := Finset.mem_filter.mpr ⟨hp, h₂⟩
          rw [← ee] at h₃
          exact (Finset.mem_filter.mp h₃).2 ha
        rw [(he _ p).mp h₁, mul_zero]
      rw [map_mul] at ht
      exact (he y p).mpr ((mul_eq_zero.mp ht).resolve_left hy)
    · by_contra hn
      exact (Finset.mem_filter.mp ((hq y).mp hy (Finset.mem_filter.mpr ⟨hp, hn⟩))).2 hb
  have hi : σ.symm ∘ (σ ∘ y) = y := funext fun i => σ.symm_apply_apply _
  exact hi ▸ hs σ.symm _ hv

end ZilberPink.AffineTest

namespace ZilberPink.Coordinates.ProjectiveModel
open Set MvPolynomial AffineTest
open private isOpen_denominator from ZilberPink.ADCRational
variable {X : Type} [TopologicalSpace X] {n l : ℕ} (M : ProjectiveModel X n)
  {x : X} {j : Fin n} {a : Vec l}

private theorem freeze_tail (q : MvPolynomial (Fin (n+l)) ℂ) (b : Vec l) :
    ∃ f : MvPolynomial (Fin n) ℂ, ∀ v : Vec n, eval (Fin.append v b) q = eval v f := by
  induction q using MvPolynomial.induction_on with
  | C u => exact ⟨C u, fun _ => by simp only [eval_C]⟩
  | add u v hu hv =>
    obtain ⟨f, hf⟩ := hu
    obtain ⟨g, hg⟩ := hv
    exact ⟨f+g, fun _ => by simp only [map_add, hf, hg]⟩
  | mul_X u i hu =>
    obtain ⟨f, hf⟩ := hu
    induction i using Fin.addCases with
    | left i => exact ⟨f * MvPolynomial.X i, fun _ => by simp [hf]⟩
    | right i => exact ⟨f * C (b i), fun _ => by simp [hf]⟩

/-- An invariant constructible condition at an arithmetic generic point holds
on a Zariski open neighborhood. Auxiliary parameters can be frozen if they
preserve all specializations of the generic tuple. -/
theorem test_open_at_generic (hj : M.rep x j ≠ 0) (hg : M.arithmeticClosure {x} = univ)
    (ha : ∀ u, Specialization.Specializes (M.chart j x) u →
      Specialization.Specializes (Fin.append (M.chart j x) a) (Fin.append u a))
    {T : Set (Vec (n+l))} (ht : Test T) (hs : ∀ σ : ArithmeticAut, ∀ u ∈ T, σ ∘ u ∈ T)
    (hx : Fin.append (M.chart j x) a ∈ T) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, M.rep y j ≠ 0 ∧ Fin.append (M.chart j y) a ∈ T := by
  obtain ⟨q, hq, h⟩ := ht.nonvanishing_specializes hs hx
  obtain ⟨f, hf⟩ := freeze_tail q a
  refine ⟨_, isOpen_denominator M j (RingHom.id ℂ) f,⟨hj, ?_⟩, fun y hy => ⟨hy.1, ?_⟩⟩
  · rw [hf] at hq
    exact hq
  apply h _ (by rw [hf];exact hy.2)
  apply ha
  apply (M.mem_arithmeticClosure_iff_chart hj hy.1).mp
  rw [hg]
  exact mem_univ y

variable [IrreducibleSpace X] {b : M.Points}

/-- Represent a parameter loop inside an open where the polynomial tests hold. -/
theorem test_loop_at_generic (hm : M.Smooth) (hj : M.rep (M.value b) j ≠ 0)
    (hg : M.arithmeticClosure {M.value b} = univ)
    (ha : ∀ u, Specialization.Specializes (M.chart j (M.value b)) u →
      Specialization.Specializes (Fin.append (M.chart j (M.value b)) a) (Fin.append u a))
    {T : Set (Vec (n+l))} (ht : Test T) (hs : ∀ σ : ArithmeticAut, ∀ u ∈ T, σ ∘ u ∈ T)
    (hx : Fin.append (M.chart j (M.value b)) a ∈ T) (g : FundamentalGroup M.Points b) :
    ∃ γ : Path b b, FundamentalGroup.fromPath (.mk γ) = g ∧
      Continuous (fun t => Fin.append (M.chart j (M.value (γ t))) a) ∧
      ∀ t, Fin.append (M.chart j (M.value (γ t))) a ∈ T := by
  obtain ⟨U, ho, hb, hU⟩ := M.test_open_at_generic hj hg ha ht hs hx
  let z : M.value ⁻¹' U := ⟨b, hb⟩
  obtain ⟨f, hf⟩ := M.open_fundamental_surjective ho hm z g
  obtain ⟨δ, hh⟩ := Path.Homotopic.Quotient.mk_surjective f.toPath
  change FundamentalGroup.fromPath (.mk δ) = f at hh
  rw [← hh] at hf
  let γ : Path b b := δ.map continuous_subtype_val
  have hp t := hU (M.value (γ t)) (δ t).property
  refine ⟨γ, hf, ?_, fun t => (hp t).2⟩
  have hv : Continuous (fun t => M.chart j (M.value (γ t))) :=
    continuous_iff_continuousAt.mpr fun t =>
      (M.continuousAt_chart (hp t).1).comp_of_eq γ.continuous.continuousAt rfl
  apply continuous_pi
  intro i
  induction i using Fin.addCases with
  | left i =>
    simp only [Fin.append_left]
    exact (continuous_apply i).comp hv
  | right i =>
    simp only [Fin.append_right]
    exact continuous_const

end ZilberPink.Coordinates.ProjectiveModel

/-!
## A finite collection of polynomial tests for the fibers of a simple equation
-/

namespace ZilberPink.Specialization
open Set Function AffineTest Coordinates
noncomputable section
local notation "k" => algebraicClosure ℚ ℂ
local notation "R" => MvPolynomial
variable {n l t m : ℕ} {I : Type}

private theorem val_expr (ι : Fin m → I) (p : R (Fin m) k) :
    Expression (fun x : I → ℂ => value (x ∘ ι) p) := by
  let f := MvPolynomial.map (algebraMap k ℂ) p
  exact ⟨MvPolynomial.rename ι f, fun x => by rw [MvPolynomial.eval_rename, MvPolynomial.eval_map];rfl⟩

private theorem param_expr (ι : Fin m → I) (j : I) (p : Polynomial (R (Fin m) k)) :
    Expression (fun x : I → ℂ => p.eval₂ (value (x ∘ ι)) (x j)) := by
  simp_rw [Polynomial.eval₂_eq_sum_range,←Fin.sum_univ_eq_sum_range]
  exact Expression.sum fun a => (val_expr ι (p.coeff a)).mul
    ⟨MvPolynomial.X j ^ a.val, fun _ => by simp only [map_pow, MvPolynomial.eval_X]⟩

theorem continuous_param (p : Polynomial (R (Fin m) k)) :
    Continuous (fun x : Vec m × ℂ => p.eval₂ (value x.1) x.2) := by
  simp only [Polynomial.eval₂_eq_sum_range]
  exact continuous_finsetSum _ fun j _ => ((continuous_value _).comp continuous_fst).mul (continuous_snd.pow _)

private theorem act_val (σ : ArithmeticAut) (u : Vec m) (p : R (Fin m) k) :
    value (σ ∘ u) p = σ (value u p) :=
  (MvPolynomial.comp_aeval_apply u σ.toAlgHom p).symm

private theorem act_param (σ : ArithmeticAut) (u : Vec m) (z : ℂ) (p : Polynomial (R (Fin m) k)) :
    p.eval₂ (value (σ ∘ u)) (σ z) = σ (p.eval₂ (value u) z) := by
  simp only [Polynomial.eval₂_eq_sum_range, map_sum, map_mul, map_pow, act_val]

variable (p : Polynomial (R (Fin (n+l)) k)) (d : R (Fin (n+l)) k)
  (r : Fin t → Polynomial (R (Fin (n+l)) k)) (S : Set (Fin n ⊕ Fin t → ℂ))

def GoodRoots : Set (Vec (n+l)) := {u |
  value u d ≠ 0 ∧ value u p.leadingCoeff ≠ 0 ∧ ∀ (z : ℂ) (a : Vec t),
    p.eval₂ (value u) z = 0 → (∀ j, a j * value u d = (r j).eval₂ (value u) z) →
      p.derivative.eval₂ (value u) z ≠ 0 ∧ Sum.elim (u ∘ Fin.castAdd l) a ∈ S}

theorem goodRoots_test (h : Test S) : Test (GoodRoots p d r S) := by
  have hv (q : R (Fin (n+l)) k) : Test {u | value u q ≠ 0} :=
    (Test.eq (val_expr id q) (Expression.const 0)).compl
  refine (hv d).inter ((hv p.leadingCoeff).inter ?_)
  let J := Fin (n+l) ⊕ Fin (t+1)
  let P (u : Vec (n+l)) (v : Vec (t+1)) :=
    p.eval₂ (value u) (v 0) = 0 → (∀ j, v j.succ * value u d = (r j).eval₂ (value u) (v 0)) →
      p.derivative.eval₂ (value u) (v 0) ≠ 0 ∧ Sum.elim (u ∘ Fin.castAdd l) (Fin.tail v) ∈ S
  have hi (q : Polynomial (R (Fin (n+l)) k)) : Test {x : J → ℂ | q.eval₂ (value (x ∘ Sum.inl)) (x (.inr 0)) = 0} :=
    Test.eq (param_expr _ _ _) (Expression.const 0)
  have hr : Test {x : J → ℂ | ∀ j : Fin t, x (.inr j.succ) * value (x ∘ Sum.inl) d =
      (r j).eval₂ (value (x ∘ Sum.inl)) (x (.inr 0))} :=
    Test.forall' fun j => Test.eq ((Expression.proj _).mul (val_expr _ _)) (param_expr _ _ _)
  have hs : Test {x : J → ℂ | Sum.elim ((x ∘ Sum.inl) ∘ Fin.castAdd l) (Fin.tail (x ∘ Sum.inr)) ∈ S} :=
    h.preimage fun i => by cases i <;> exact Expression.proj _
  have hh : Test {x : J → ℂ | P (x ∘ Sum.inl) (x ∘ Sum.inr)} := by
    convert (hi p).compl.union (hr.compl.union ((hi p.derivative).compl.inter hs)) using 1
    ext x
    simp only [mem_setOf_eq, mem_union, mem_compl_iff, mem_inter_iff, P, comp_apply, imp_iff_not_or]
  convert Test.for_all (P := P) hh using 1
  ext u
  exact ⟨fun h v => h (v 0) (Fin.tail v), fun h z a => by simpa only [P, Fin.cons_zero, Fin.cons_succ, Fin.tail_cons] using h (Fin.cons z a)⟩

theorem goodRoots_stable (hs : ∀ σ : ArithmeticAut, ∀ u ∈ S, σ ∘ u ∈ S)
    (σ : ArithmeticAut) (u : Vec (n+l)) (hu : u ∈ GoodRoots p d r S) :
    σ ∘ u ∈ GoodRoots p d r S := by
  refine ⟨by simpa only [act_val, ne_eq, map_eq_zero] using hu.1,
    by simpa only [act_val, ne_eq, map_eq_zero] using hu.2.1, ?_⟩
  intro z a hz ha
  obtain ⟨w, rfl⟩ := σ.surjective z
  have hw : p.eval₂ (value u) w = 0 := by simpa only [act_param, map_eq_zero] using hz
  have hc j : (σ.symm ∘ a) j * value u d = (r j).eval₂ (value u) w := by
    apply σ.injective
    simpa only [map_mul, comp_apply, AlgEquiv.apply_symm_apply, act_val, act_param] using ha j
  obtain ⟨hn, hj⟩ := hu.2.2 w (σ.symm ∘ a) hw hc
  refine ⟨by simpa only [act_param, ne_eq, map_eq_zero] using hn, ?_⟩
  convert hs σ _ hj using 1
  ext i
  cases i <;> simp

end
end ZilberPink.Specialization

/-!
## Continue algebraic data along a representative of any based parameter loop
-/

namespace ZilberPink.Specialization
open Set Function Coordinates AffineTest
open scoped unitInterval
noncomputable section
variable {m n t : ℕ}

private theorem continue_root {h : I → Vec m} (hc : Continuous h)
    {p : Polynomial (ParamPoly m)} (hp : p.Monic)
    (hs : ∀ t z, p.eval₂ (value (h t)) z = 0 → p.derivative.eval₂ (value (h t)) z ≠ 0)
    {z : ℂ} (hz : p.eval₂ (value (h 0)) z = 0) :
    ∃ a : I → ℂ, Continuous a ∧ a 0 = z ∧ ∀ t, p.eval₂ (value (h t)) (a t) = 0 := by
  let f : ParamPoly m →+* MvPolynomial (Fin m) ℂ := MvPolynomial.map (algebraMap _ ℂ)
  have he (u : Vec m) : (MvPolynomial.eval u).comp f = value u := by
    apply RingHom.ext
    intro q
    exact MvPolynomial.eval_map _ _ _
  have hs' t : h t ∈ PrimeChart.simpleLocus (p.map f) := by
    intro w
    rw [Polynomial.derivative_map, Polynomial.eval₂_map, Polynomial.eval₂_map, he]
    exact hs t w
  have hS : Convex ℝ I := convex_Icc _ _
  haveI := hS.contractibleSpace ⟨0, le_rfl, zero_le_one⟩
  haveI := hS.locPathConnectedSpace
  obtain ⟨a, ha, hz, hr⟩ := PrimeChart.exists_continuous_root (a := 0) (z := z) (hp.map f)
    hc hs' (by rw [Polynomial.eval₂_map, he];exact hz)
  exact ⟨a, ha, hz, by simpa only [Polynomial.eval₂_map, he] using hr⟩

namespace PrimitiveCoordinates
variable {v : Vec n} {y : Vec t} (D : PrimitiveCoordinates v y) {S : Set (Fin n ⊕ Fin t → ℂ)}

private theorem take_left (w : Vec n) : D.arg w ∘ Fin.castAdd D.l = w :=
  funext fun i => Fin.append_left _ _ i

theorem good_data (hs : ∀ τ : ArithmeticAut, ∀ u ∈ S, τ ∘ u ∈ S) (hy : Sum.elim v y ∈ S) :
    D.arg v ∈ GoodRoots D.poly D.den D.num S := by
  refine ⟨D.den_ne, D.leading_ne, fun z b hz hb => ⟨D.simple z hz, ?_⟩⟩
  obtain ⟨τ, hv, hr⟩ := D.conjugate z hz
  have he : b = D.read v z := funext fun j => (eq_div_iff D.den_ne).mpr (hb j)
  rw [D.take_left, he,←hr]
  convert hs τ _ hy using 1
  ext i
  cases i with
  | inl j => exact (congrFun hv j).symm
  | inr _ => rfl

theorem good_read {w : Vec n} (hw : D.arg w ∈ GoodRoots D.poly D.den D.num S)
    (z : ℂ) (hz : D.poly.eval₂ (value (D.arg w)) z = 0) :
    D.poly.derivative.eval₂ (value (D.arg w)) z ≠ 0 ∧ Sum.elim w (D.read w z) ∈ S := by
  have h := hw.2.2 z (D.read w z) hz (fun _ => div_mul_cancel₀ _ hw.1)
  rwa [D.take_left] at h

theorem along {w : I → Vec n} (hw : Continuous (D.arg ∘ w))
    (h₀ : w 0 = v) (h₁ : w 1 = v) (hu : ∀ a, D.arg (w a) ∈ GoodRoots D.poly D.den D.num S) :
    ∃ (r : I → Vec t) (τ : ArithmeticAut), Continuous r ∧ r 0 = y ∧ r 1 = τ ∘ y ∧ τ ∘ v = v ∧
      ∀ a, Sum.elim (w a) (r a) ∈ S := by
  have hh : D.poly.eval₂ (value ((D.arg ∘ w) 0)) D.θ = 0 := by rw [comp_apply, h₀, D.root]
  obtain ⟨z, hz, he, hroot⟩ := continue_root hw D.monic
    (fun a b h => (D.good_read (hu a) b h).1) hh
  have hl : D.poly.eval₂ (value (D.arg v)) (z 1) = 0 := by simpa only [comp_apply, h₁] using hroot 1
  obtain ⟨τ, hv, hτ⟩ := D.conjugate (z 1) hl
  refine ⟨fun a => D.read (w a) (z a), τ, ?_, by simp only [h₀, he, D.read_self], by simp only [h₁, hτ], hv,
    fun a => (D.good_read (hu a) _ (hroot a)).2⟩
  exact continuous_pi fun j => ((continuous_param (D.num j)).comp (hw.prodMk hz)).div₀
    ((continuous_value D.den).comp hw) (fun a => (hu a).1)

end PrimitiveCoordinates
end
end ZilberPink.Specialization

/-!
## Lifts through invariant constructible relations at a generic parameter
-/

namespace ZilberPink.Coordinates.ProjectiveModel
open Function Set AffineTest Specialization
open scoped unitInterval
noncomputable section
variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} (M : ProjectiveModel X n)
    {b : M.Points} {j : Fin n} (hm : M.Smooth) (hj : M.rep (M.value b) j ≠ 0)
    (hg : M.arithmeticClosure {M.value b} = univ)

include hm hj hg
private theorem lift_data_fin {t : ℕ} {S : Set (Fin n ⊕ Fin t → ℂ)} (h : Test S)
    (hs : ∀ τ : ArithmeticAut, ∀ u ∈ S, τ ∘ u ∈ S)
    (y : Vec t) (hy : Sum.elim (M.chart j (M.value b)) y ∈ S) (g : FundamentalGroup M.Points b) :
    ∃ (γ : Path b b) (r : I → Vec t) (τ : ArithmeticAut), FundamentalGroup.fromPath (.mk γ) = g ∧
      Continuous r ∧ r 0 = y ∧ r 1 = τ ∘ y ∧ τ ∘ M.chart j (M.value b) = M.chart j (M.value b) ∧
      ∀ a, Sum.elim (M.chart j (M.value (γ a))) (r a) ∈ S := by
  obtain ⟨D⟩ := exists_primitive_coordinates (M.chart j (M.value b)) y
  obtain ⟨γ, hγ, hc, hu⟩ := M.test_loop_at_generic hm hj hg (fun _ h => D.specializes h)
    (goodRoots_test _ _ _ _ h) (goodRoots_stable _ _ _ _ hs) (D.good_data hs hy) g
  obtain ⟨r, τ, hr⟩ := D.along (w := fun a => M.chart j (M.value (γ a))) hc
    (by simp only [γ.source]) (by simp only [γ.target]) hu
  exact ⟨γ, r, τ, hγ, hr⟩

/-- A representative of any based loop supports continuous witnesses of an
arithmetic constructible condition, starting at prescribed data and ending
at a conjugate over the chart coordinates. -/
theorem generic_loop_data {J : Type} [Finite J] {S : Set (Fin n ⊕ J → ℂ)} (h : Test S)
    (hs : ∀ τ : ArithmeticAut, ∀ u ∈ S, τ ∘ u ∈ S)
    (y : J → ℂ) (hy : Sum.elim (M.chart j (M.value b)) y ∈ S) (g : FundamentalGroup M.Points b) :
    ∃ (γ : Path b b) (r : I → J → ℂ) (τ : ArithmeticAut), FundamentalGroup.fromPath (.mk γ) = g ∧
      Continuous r ∧ r 0 = y ∧ r 1 = τ ∘ y ∧ τ ∘ M.chart j (M.value b) = M.chart j (M.value b) ∧
      ∀ a, Sum.elim (M.chart j (M.value (γ a))) (r a) ∈ S := by
  letI := Fintype.ofFinite J
  let e := Fintype.equivFin J
  let a : Fin n ⊕ J → Fin n ⊕ Fin (Fintype.card J) := Sum.map id e
  let S' := {u : Fin n ⊕ Fin (Fintype.card J) → ℂ | u ∘ a ∈ S}
  have h' : Test S' := h.preimage fun i => Expression.proj (a i)
  have hs' : ∀ τ : ArithmeticAut, ∀ u ∈ S', τ ∘ u ∈ S' := fun τ u hu => hs τ _ hu
  have he (v : Vec n) (z : Vec (Fintype.card J)) :
      Sum.elim v z ∘ a = Sum.elim v (z ∘ e) := by ext i;cases i <;> rfl
  have he' : (y ∘ e.symm) ∘ e = y := funext fun i => congrArg y (e.symm_apply_apply i)
  have hy' : Sum.elim (M.chart j (M.value b)) (y ∘ e.symm) ∈ S' := by
    change _ ∘ a ∈ S
    rwa [he, he']
  obtain ⟨γ, r, τ, hγ, hc, h₀, h₁, hv, hu⟩ := M.lift_data_fin hm hj hg h' hs' _ hy' g
  refine ⟨γ, fun t => r t ∘ e, τ, hγ, continuous_pi fun i => (continuous_apply _).comp hc,
    by simp only [h₀, he'], by simp only [h₁, comp_assoc, he'], hv, fun t => ?_⟩
  rw [←he]
  exact hu t

end
end ZilberPink.Coordinates.ProjectiveModel
