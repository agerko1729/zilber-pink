import ZilberPink.CommonPole.Curves
import ZilberPink.CommonPole.IntegralSeries
import ZilberPink.DisjointCuspClass
import ZilberPink.ModularValuationPrime

/-!
# Polynomial families with a common pole
At the prime associated with slot i, integral parameters separate slot i
from the others. At nonintegral parameters the other slots lie close
together relative to their size.
-/

namespace ZilberPink.Legendre.ModularValuation

open Factors Coordinates Set
noncomputable section

private theorem inv_one_add (V : ValuationSubring ℂ) {x : ℂ} (hx : x ∈ V.nonunits) :
    (1+x)⁻¹ ∈ V ∧ 1+x ≠ 0 := by
  have h : 1+x ∉ V.nonunits := by
    intro he
    have hh := V.nonunits.sub_mem he hx
    simp [V.mem_nonunits_iff_or,V.one_mem] at hh
  rw [V.mem_nonunits_iff_or] at h
  tauto

private theorem invpow_small (V : ValuationSubring ℂ) {t : ℂ} (ht : t ∉ V)
    {d : ℕ} (hd : 0 < d) : (t^d)⁻¹ ∈ V.nonunits := by
  have hi := V.inv_mem_nonunits_iff.mpr (Or.inr ht)
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  rw [←inv_pow,pow_succ]
  exact mul_nonunit V (V.toSubring.pow_mem (V.nonunits_subset hi) _) hi

private theorem scaled_poly (V : ValuationSubring ℂ) {t : ℂ} (ht : t ∉ V)
    {d : ℕ} (b : Polynomial ℤ) (hb : b.natDegree ≤ d) :
    Polynomial.aeval t b / t^d ∈ V := by
  have ht0 : t ≠ 0 := by rintro rfl;exact ht V.zero_mem
  have hi := V.inv_mem_nonunits_iff.mpr (Or.inr ht)
  rw [Polynomial.aeval_def,Polynomial.eval₂_eq_sum_range,Finset.sum_div]
  refine V.toSubring.sum_mem fun n hn => ?_
  have h : n ≤ d := le_trans (Nat.le_of_lt_succ (Finset.mem_range.mp hn)) hb
  rw [mul_div_assoc,show t^n/t^d = (t⁻¹)^(d-n) by
    rw [inv_pow,pow_sub₀ t ht0 h];field_simp]
  exact V.toSubring.mul_mem (intCast_mem _ _) (V.toSubring.pow_mem (V.nonunits_subset hi) _)

/-- A prime for each coordinate, and integral lower order and leading perturbations. -/
structure CuspFamily (k : ℕ) where
  p : Fin k → ℕ
  prime : ∀ i, (p i).Prime
  inj : Function.Injective p
  d : ℕ
  pos : 0 < d
  b : Fin k → Polynomial ℤ
  degree : ∀ i, (b i).natDegree ≤ d

namespace CuspFamily

variable {k : ℕ} (F : CuspFamily k) (i : Fin k)

def product : ℕ := ∏ j, F.p j

def omitted : ℕ := ∏ j ∈ Finset.univ.erase i, F.p j

theorem product_eq : F.product = F.omitted i * F.p i :=
  (Finset.prod_erase_mul _ _ (Finset.mem_univ i)).symm

theorem prime_not_dvd : ¬ F.p i ∣ F.omitted i := by
  intro h
  obtain ⟨j,hj,he⟩ := ((F.prime i).prime.dvd_finsetProd_iff _).mp h
  have e := ((Nat.dvd_prime (F.prime j)).mp he).resolve_left (F.prime i).ne_one
  exact (Finset.mem_erase.mp hj).1 (F.inj e.symm)

def offset : ℂ := (F.omitted i:ℂ) / (F.p i:ℂ)

def poly : Polynomial ℂ :=
  Polynomial.X^F.d + Polynomial.C (F.offset i) +
    Polynomial.C ((F.product:ℂ)^2) * (F.b i).map (algebraMap ℤ ℂ)

theorem eval_poly (t : ℂ) :
    (F.poly i).eval t = t^F.d + F.offset i + (F.product:ℂ)^2 * Polynomial.aeval t (F.b i) := by
  simp only [poly,Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_pow,
    Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_map,Polynomial.aeval_def]

variable (V : ValuationSubring ℂ) (hp : ∀ n : ℕ, (n:ℂ) ∈ V.nonunits ↔ F.p i ∣ n)
include hp

theorem offset_out : F.offset i ∉ V := by
  intro he
  have ht := mul_nonunit V he ((hp _).mpr dvd_rfl)
  have h : (F.p i:ℂ) ≠ 0 := by exact_mod_cast (F.prime i).ne_zero
  rw [offset,div_mul_cancel₀ _ h] at ht
  exact F.prime_not_dvd i ((hp _).mp ht)

theorem offset_div_mem {j : Fin k} (hj : j ≠ i) : F.offset j / (F.p i:ℂ) ∈ V := by
  have hu : (F.p j:ℂ)⁻¹ ∈ V := by
    by_contra hn
    obtain hh|hh := (Nat.dvd_prime (F.prime j)).mp ((hp _).mp (V.mem_nonunits_iff_or.mpr (Or.inr hn)))
    · exact (F.prime i).ne_one hh
    exact hj (F.inj hh.symm)
  have h₁ : (F.p i:ℂ) ≠ 0 := by exact_mod_cast (F.prime i).ne_zero
  have h₂ : (F.p j:ℂ) ≠ 0 := by exact_mod_cast (F.prime j).ne_zero
  have ee : (F.omitted j:ℂ) * F.p j = (F.omitted i:ℂ) * F.p i := by
    exact_mod_cast (F.product_eq j).symm.trans (F.product_eq i)
  rw [show F.offset j/(F.p i:ℂ) = (F.omitted i:ℂ) * ((F.p j:ℂ)⁻¹)^2 by
    unfold offset; field_simp;linear_combination ee]
  exact V.toSubring.mul_mem (natCast_mem _ _) (V.toSubring.pow_mem hu _)

theorem integral_iff {t : ℂ} (ht : t ∈ V) (j : Fin k) :
    (F.poly j).eval t ∈ V ↔ j ≠ i := by
  have hb : Polynomial.aeval t (F.b j) ∈ V := by
    rw [Polynomial.aeval_def,Polynomial.eval₂_eq_sum_range]
    exact V.toSubring.sum_mem fun n _ =>
      V.toSubring.mul_mem (intCast_mem _ _) (V.toSubring.pow_mem ht n)
  have hc : (F.product:ℂ)^2 * Polynomial.aeval t (F.b j) ∈ V :=
    V.toSubring.mul_mem (V.toSubring.pow_mem (natCast_mem _ _) _) hb
  have hd := V.toSubring.pow_mem ht F.d
  rw [F.eval_poly]
  constructor
  · intro h he
    subst j
    exact F.offset_out i V hp (by simpa using V.toSubring.sub_mem (V.toSubring.sub_mem h hc) hd)
  intro hj
  have h₀ : (F.p i:ℂ) ≠ 0 := by exact_mod_cast (F.prime i).ne_zero
  have he := V.toSubring.mul_mem (F.offset_div_mem i V hp hj) (natCast_mem V.toSubring (F.p i))
  rw [div_mul_cancel₀ _ h₀] at he
  exact V.toSubring.add_mem (V.toSubring.add_mem hd he) hc

theorem near {t : ℂ} (ht : t ∉ V) {j : Fin k} (hj : j ≠ i) :
    ∃ a ∈ V.nonunits, (F.poly j).eval t = t^F.d * (1+(F.p i:ℂ)*a) := by
  have ht0 : t ≠ 0 := by rintro rfl;exact ht V.zero_mem
  have h₀ : (F.p i:ℂ) ≠ 0 := by exact_mod_cast (F.prime i).ne_zero
  let p : ℂ := F.p i
  let q : ℂ := F.omitted i
  let a := F.offset j / p * (t^F.d)⁻¹ + q^2 * (Polynomial.aeval t (F.b j) / t^F.d)*p
  have ha : a ∈ V.nonunits := V.nonunits.add_mem
    (mul_nonunit V (F.offset_div_mem i V hp hj) (invpow_small V ht F.pos))
    (mul_nonunit V (V.toSubring.mul_mem (V.toSubring.pow_mem (natCast_mem V.toSubring _) _)
      (scaled_poly V ht (F.b j) (F.degree j))) ((hp _).mpr dvd_rfl))
  refine ⟨a,ha,?_⟩
  rw [F.eval_poly,F.product_eq i,Nat.cast_mul]
  dsimp only [a,p,q]
  field_simp
  ring

theorem outside {t : ℂ} (ht : t ∉ V) {j : Fin k} (hj : j ≠ i) :
    (F.poly j).eval t ∉ V := by
  obtain ⟨a,ha,he⟩ := F.near i V hp ht hj
  have hu := inv_one_add V (mul_nonunit V (natCast_mem V.toSubring (F.p i)) ha)
  have h₀ : t ≠ 0 := by rintro rfl;exact ht V.zero_mem
  rw [he]
  intro h
  have hh := V.toSubring.mul_mem h hu.1
  rw [mul_assoc,mul_inv_cancel₀ hu.2,mul_one] at hh
  exact (V.inv_mem_nonunits_iff.mp (invpow_small V ht F.pos)).resolve_left (pow_ne_zero _ h₀) hh

theorem relative {t : ℂ} (ht : t ∉ V) {j l : Fin k} (hj : j ≠ i) (hl : l ≠ i) :
    ((F.poly l).eval t - (F.poly j).eval t) / ((F.p i:ℂ) * (F.poly j).eval t) ∈ V.nonunits := by
  obtain ⟨a,ha,ea⟩ := F.near i V hp ht hj
  obtain ⟨b,hb,eb⟩ := F.near i V hp ht hl
  have hu := inv_one_add V (mul_nonunit V (natCast_mem V.toSubring (F.p i)) ha)
  have h₀ : t ≠ 0 := by rintro rfl;exact ht V.zero_mem
  have h₁ : (F.p i:ℂ) ≠ 0 := by exact_mod_cast (F.prime i).ne_zero
  convert mul_nonunit V hu.1 (V.nonunits.sub_mem hb ha) using 1
  rw [ea,eb]
  field_simp [hu.2]
  ring

omit hp

theorem poly_inj : Function.Injective F.poly := by
  intro j l h
  obtain ⟨S,hS⟩ := exists_over_prime (F.prime l)
  by_contra he
  have hh := (F.integral_iff l S hS S.zero_mem j).mpr he
  rw [h] at hh
  exact (F.integral_iff l S hS S.zero_mem l).mp hh rfl

end CuspFamily
end
end ZilberPink.Legendre.ModularValuation

/-! At a loss of at least two, a local constraint excludes all CM
coordinates and forces every correspondence to lie on the diagonal. -/

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors
noncomputable section

variable {k : ℕ} {u : Fin k → ℂ}

def Constrained (u : Fin k → ℂ) (i : Fin k) : Prop :=
  u i ∈ exceptional ∨ ∃ j, i ≠ j ∧ PeriodMatch (u i) (u j)

structure Complementary (u : Fin k → ℂ) : Prop where
  ordinary : ∀ {i j}, Constrained u i → j ≠ i → u j ∉ exceptional
  diagonal : ∀ {i j l}, Constrained u i → j ≠ i → l ≠ i →
    PeriodMatch (u j) (u l) → jInvariant (u j) = jInvariant (u l)

private theorem rank_le_of_delete (i : Fin k)
    (h : ∀ j, j ≠ i → u j ∉ exceptional)
    (hm : ∀ j l, j ≠ i → l ≠ i → PeriodMatch (u j) (u l) → j = l) :
    k ≤ (parameterClasses u).ncard + 1 := by
  classical
  let f := fun j => {l | PeriodMatch (u j) (u l)}
  have hi : InjOn f {i}ᶜ := by
    intro j hj l hl he
    exact hm j l hj hl ((same_class_iff (periods u) j l).mp he)
  have hs : f '' {i}ᶜ ⊆ parameterClasses u := by
    rintro _ ⟨j,hj,rfl⟩
    exact ⟨j,h j hj,rfl⟩
  have he := ncard_le_ncard hs
  rw [hi.ncard_image,ncard_compl,ncard_singleton,Nat.card_fin] at he
  omega

theorem Complementary.at_loss (h : Complementary u)
    (hd : (parameterClasses u).ncard + 2 ≤ k) :
    (∀ i, u i ∉ exceptional) ∧
    (∀ i j, PeriodMatch (u i) (u j) → jInvariant (u i) = jInvariant (u j)) ∧
    ¬ Function.Injective (fun i => jInvariant (u i)) := by
  have ho (i : Fin k) (he : u i ∈ exceptional) : False := by
    have hh := rank_le_of_delete (u:=u) i (fun _ hj => h.ordinary (Or.inl he) hj)
      (fun j l hj _ hm => by
        by_contra hn
        exact h.ordinary (Or.inr ⟨l,hn,hm⟩) hj.symm he)
    omega
  have hm (i j : Fin k) (he : PeriodMatch (u i) (u j)) :
      jInvariant (u i) = jInvariant (u j) := by
    by_contra hn
    have ha (l : Fin k) (hi : l ≠ i) (hj : l ≠ j) : ¬ Constrained u l :=
      fun hl => hn (h.diagonal hl hi.symm hj.symm he)
    have hh := rank_le_of_delete (u:=u) i (fun l _ => ho l) (fun a b hai hbi hab => by
      by_contra heq
      have hba : b ≠ a := Ne.symm heq
      by_cases haj : a = j
      · exact ha b hbi (haj ▸ hba) (Or.inr ⟨a,hba,Related.symm hab⟩)
      exact ha a hai haj (Or.inr ⟨b,heq,hab⟩))
    omega
  refine ⟨ho,hm,fun hi => ?_⟩
  have hf : DisjointCusp.Free u := ⟨ho,fun i j hij he => hij (hi (hm i j he))⟩
  rw [hf.rank,Nat.card_fin] at hd
  omega

end
end ZilberPink.Legendre.ModularValuation

/-! Finite optima in closed subsets of the lifted polynomial families. -/

namespace ZilberPink.Legendre.ModularValuation.CuspFamily

open Set Factors Coordinates TriangleCusp ModelObj
noncomputable section

variable {k : ℕ} (F : CuspFamily k) {t : ℂ} {u : Fin k → ℂ}

theorem complementary (hu : ∀ i, u i ∉ twice ∧ jInvariant (u i) = (F.poly i).eval t) :
    Complementary u := by
  choose V hv using fun i => exists_over_prime (F.prime i)
  have ht {i : Fin k} (hi : Constrained u i) : t ∉ V i := by
    intro ht
    haveI : IsIntegrallyClosedIn (V i).toSubring ℂ := inferInstanceAs (IsIntegrallyClosedIn (V i) ℂ)
    have h (j : Fin k) : jInvariant (u j) ∈ V i ↔ j ≠ i := by
      rw [(hu j).2,F.integral_iff i (V i) (hv i) ht]
    rcases hi with he|⟨j,hj,he⟩
    · exact (h i).mp (mem_of_exceptional (V i).toSubring he) rfl
    exact (h i).mp ((periodMatch_iff (V i).toSubring (hu i).1 (hu j).1 he).mpr
      ((h j).mpr hj.symm)) rfl
  have hx {i j : Fin k} (hi : Constrained u i) (hj : j ≠ i) : jInvariant (u j) ∉ V i := by
    rw [(hu j).2]
    exact F.outside i (V i) (hv i) (ht hi) hj
  constructor
  · intro i j hi hj he
    haveI : IsIntegrallyClosedIn (V i).toSubring ℂ := inferInstanceAs (IsIntegrallyClosedIn (V i) ℂ)
    exact hx hi hj (mem_of_exceptional (V i).toSubring he)
  intro i j l hi hj hl he
  by_contra hn
  apply periodMatch_relative_gap (V i) ((hv i _).mpr dvd_rfl) (F.prime i).ne_zero
    (hu j).1 (hu l).1 he hn (hx hi hj)
  rw [(hu j).2,(hu l).2]
  exact F.relative i (V i) (hv i) (ht hi) hj hl

def collisions : Set ℂ :=
  {t | ¬ Function.Injective (fun i => (F.poly i).eval t)}

theorem finite_collisions : F.collisions.Finite := by
  let B (i j : Fin k) := {t : ℂ | i ≠ j ∧ (F.poly i).eval t = (F.poly j).eval t}
  have hb (i j : Fin k) : (B i j).Finite := by
    by_cases he : i = j
    · simp [B,he]
    refine (Polynomial.finite_setOf_isRoot (sub_ne_zero.mpr (F.poly_inj.ne he))).subset ?_
    rintro t ⟨_,ht⟩
    simp [Polynomial.IsRoot,ht]
  apply (finite_iUnion fun i => finite_iUnion fun j => hb i j).subset
  intro t ht
  unfold collisions Function.Injective at ht
  simp only [mem_setOf_eq,not_forall] at ht
  obtain ⟨i,j,he,hn⟩ := ht
  exact mem_iUnion₂.mpr ⟨i,j,hn,he⟩

theorem at_loss (hu : ∀ i, u i ∉ twice ∧ jInvariant (u i) = (F.poly i).eval t)
    (hd : (parameterClasses u).ncard + 2 ≤ k) :
    (∀ i, u i ∉ exceptional) ∧
    (∀ i j, PeriodMatch (u i) (u j) → jInvariant (u i) = jInvariant (u j)) ∧ t ∈ F.collisions := by
  obtain ⟨ho,hm,hi⟩ := (F.complementary hu).at_loss hd
  exact ⟨ho,hm,fun h => hi fun i j he => h ((hu i).2.symm.trans (he.trans (hu j).2))⟩

theorem finite_optima {A : Set (power k).X} (hA : IsClosed A) (hs : A ⊆ polynomialCurve F.poly) :
    (optima (joint k).V.data.e (inside A)).Finite :=
  finite_optima_polynomialCurve F.finite_collisions
    (fun _ _ hu hd => (F.at_loss hu hd).2.2) hA hs

end
end ZilberPink.Legendre.ModularValuation.CuspFamily
