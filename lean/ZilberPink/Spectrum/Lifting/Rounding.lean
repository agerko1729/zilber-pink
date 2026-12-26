import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.NumberTheory.Cyclotomic.PrimitiveRoots
import Mathlib.RingTheory.Trace.Basic
import Mathlib.NumberTheory.NumberField.Units.DirichletTheorem

/-!
# Lifts above the chosen infinite embeddings

A prime cyclotomic extension gives an arbitrarily large relative
degree. Over a totally complex field, the extensions of the chosen
embeddings enumerate the infinite places of the larger field once
each. We distinguish index zero for the unnormalized trace in §A6
of OpenAI's *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.TraceCover
open Module NumberField
noncomputable section
universe u
variable (K : Type u) [Field K] [NumberField K]

theorem exists_large (n : ℕ) :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (_ : Algebra K L), n < finrank K L := by
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (finrank ℚ K * n + 2)
  letI : NeZero p := ⟨hp'.ne_zero⟩
  let L := CyclotomicField p K
  refine ⟨L, inferInstance, inferInstance, inferInstance, ?_⟩
  have h := IsCyclotomicExtension.zeta_spec p K L
  have hd := h.lcm_totient_le_finrank h (K := ℚ)
    (by simpa using Polynomial.cyclotomic.irreducible_rat hp'.pos)
  rw [Nat.lcm_self, Nat.totient_prime hp', ← finrank_mul_finrank ℚ K L] at hd
  by_contra! hn
  have := hd.trans (Nat.mul_le_mul_left _ hn)
  omega

variable (L : Type*) [Field L] [NumberField L] [Algebra K L]

def first : Fin (finrank K L) := ⟨0, finrank_pos⟩

private def enum [Algebra K ℂ] : Fin (finrank K L) ≃ (L →ₐ[K] ℂ) :=
  (Fintype.equivFinOfCardEq (AlgHom.card K L ℂ)).symm

variable {K}

def lift (v : InfinitePlace K) (i : Fin (finrank K L)) : L →+* ℂ :=
  letI := v.embedding.toAlgebra
  (enum K L i).toRingHom

@[simp] theorem lift_algebraMap (v : InfinitePlace K) (i : Fin (finrank K L)) (x : K) :
    lift L v i (algebraMap K L x) = v.embedding x := by
  letI := v.embedding.toAlgebra
  exact (enum K L i).commutes x

@[simp] theorem lift_comp (v : InfinitePlace K) (i : Fin (finrank K L)) :
    (lift L v i).comp (algebraMap K L) = v.embedding :=
  RingHom.ext fun x => lift_algebraMap L v i x

theorem trace_sum (v : InfinitePlace K) (x : L) :
    v.embedding (Algebra.trace K L x) = ∑ i, lift L v i x := by
  letI := v.embedding.toAlgebra
  exact (trace_eq_sum_embeddings ℂ (x := x)).trans ((enum K L).sum_comp (fun σ => σ x)).symm

theorem lift_injective (v : InfinitePlace K) : Function.Injective (lift L v) := by
  letI := v.embedding.toAlgebra
  exact AlgHom.coe_ringHom_injective.comp (enum K L).injective

theorem lift_exhaustive (v : InfinitePlace K) (σ : L →+* ℂ)
    (h : σ.comp (algebraMap K L) = v.embedding) : ∃! i, lift L v i = σ := by
  letI := v.embedding.toAlgebra
  let f : L →ₐ[K] ℂ := { σ with commutes' := RingHom.congr_fun h }
  obtain ⟨i, hi⟩ := (enum K L).surjective f
  have he : lift L v i = σ := congrArg AlgHom.toRingHom hi
  exact ⟨i, he, fun _ hj => lift_injective L v (hj.trans he.symm)⟩

theorem lift_trace (v : InfinitePlace K) (i : Fin (finrank K L)) (x : L) :
    lift L v i (algebraMap K L (Algebra.trace K L x)) = ∑ j, lift L v j x := by
  rw [lift_algebraMap, trace_sum]

private theorem comap_lift (v : InfinitePlace K) (i : Fin (finrank K L)) :
    (InfinitePlace.mk (lift L v i)).comap (algebraMap K L) = v := by
  rw [InfinitePlace.comap_mk, lift_comp, InfinitePlace.mk_embedding]

variable (K) [IsTotallyComplex K]

/-- All the infinite places upstairs, without duplicating conjugate embeddings. -/
def index : InfinitePlace K × Fin (finrank K L) ≃ InfinitePlace L :=
  Equiv.ofBijective (fun p => InfinitePlace.mk (lift L p.1 p.2)) (by
    constructor
    · rintro ⟨v,i⟩ ⟨w,j⟩ h
      have he := congrArg (fun s : InfinitePlace L => s.comap (algebraMap K L)) h
      simp only [comap_lift] at he
      subst w
      rcases InfinitePlace.mk_eq_iff.mp h with h | h
      · exact congrArg (Prod.mk v) (lift_injective L v h)
      have hc := congrArg (fun σ : L →+* ℂ => σ.comp (algebraMap K L)) h
      simp only [ComplexEmbedding.conjugate_comp, lift_comp] at hc
      exact (IsTotallyComplex.complexEmbedding_not_isReal v.embedding
        (ComplexEmbedding.isReal_iff.mpr hc)).elim
    · intro w
      let v := w.comap (algebraMap K L)
      have he : InfinitePlace.mk (w.embedding.comp (algebraMap K L)) = InfinitePlace.mk v.embedding := by
        rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding, InfinitePlace.mk_embedding]
      rcases InfinitePlace.mk_eq_iff.mp he with h | h
      · obtain ⟨i, hi, _⟩ := lift_exhaustive L v w.embedding h
        exact ⟨(v,i), (congrArg InfinitePlace.mk hi).trans (InfinitePlace.mk_embedding w)⟩
      rw [← ComplexEmbedding.conjugate_comp] at h
      obtain ⟨i, hi, _⟩ := lift_exhaustive L v _ h
      exact ⟨(v,i), (congrArg InfinitePlace.mk hi).trans
        ((InfinitePlace.mk_conjugate_eq _).trans (InfinitePlace.mk_embedding w))⟩)

variable {K}

@[simp] theorem mk_lift (v : InfinitePlace K) (i : Fin (finrank K L)) :
    InfinitePlace.mk (lift L v i) = index K L (v,i) := rfl

@[simp] theorem comap_index (v : InfinitePlace K) (i : Fin (finrank K L)) :
    (index K L (v,i)).comap (algebraMap K L) = v := comap_lift L v i

end
end ZilberPink.Spectrum.TraceCover

/-!
## Approximation at the archimedean places

The image of the logarithmic unit embedding is a full lattice.
The product formula restores the omitted coordinate.
-/

namespace ZilberPink.Spectrum.LatticeLift
open NumberField NumberField.Units NumberField.Units.dirichletUnitTheorem
noncomputable section
variable (K : Type*) [Field K] [NumberField K]

/-- Every real vector with weighted sum zero differs by a bounded
amount from the logarithms of one common algebraic unit. -/
theorem unit_approx :
    ∃ C : ℝ, ∀ a : InfinitePlace K → ℝ, (∑ v, (v.mult:ℝ) * a v) = 0 →
      ∃ u : (𝓞 K)ˣ, ∀ v : InfinitePlace K, |Real.log (v (u:K)) - a v| ≤ C := by
  classical
  let B := (basisUnitLattice K).ofZLatticeBasis ℝ (unitLattice K)
  let D := ∑ i, ‖B i‖
  have hd : 0 ≤ D := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  let T := {v : InfinitePlace K // v ≠ w₀}
  refine ⟨(Fintype.card T + 1) * D, fun a ha => ?_⟩
  let y : logSpace K := fun v => v.val.mult * a v
  have hm : (ZSpan.floor B y : logSpace K) ∈ unitLattice K := by
    have he : Submodule.span ℤ (Set.range B) = unitLattice K := (basisUnitLattice K).ofZLatticeBasis_span ℝ
    exact he.le (ZSpan.floor B y).property
  obtain ⟨u,_,hu⟩ := hm
  let x := u.toMul
  let E (v : InfinitePlace K) := (v.mult:ℝ) * (a v - Real.log (v (x:K)))
  have he (v : T) : |E v| ≤ D := by
    have ht := (norm_le_pi_norm (ZSpan.fract B y) v).trans (ZSpan.norm_fract_le B y)
    change |y v - (ZSpan.floor B y : logSpace K) v| ≤ D at ht
    rw [← hu] at ht
    unfold E
    rw [mul_sub]
    exact ht
  have hsum : ∑ v, E v = 0 := by
    simp only [E,mul_sub,Finset.sum_sub_distrib,ha,sum_mult_mul_log,sub_self]
  rw [Fintype.sum_eq_add_sum_subtype_ne _ w₀,add_eq_zero_iff_eq_neg] at hsum
  refine ⟨x,fun v => ?_⟩
  have hv : |Real.log (v (x:K)) - a v| ≤ |E v| := by
    rw [abs_sub_comm,show |E v| = (v.mult:ℝ) * |a v - Real.log (v (x:K))| by
      simp only [E,abs_mul,Nat.abs_cast]]
    exact le_mul_of_one_le_left (abs_nonneg _) (Nat.one_le_cast.mpr InfinitePlace.mult_pos)
  refine hv.trans ?_
  rcases eq_or_ne v w₀ with rfl | h
  · rw [hsum,abs_neg]
    calc
      _ ≤ ∑ v : T, |E v| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _v : T, D := Finset.sum_le_sum fun v _ => he v
      _ ≤ _ := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hd
  exact (he ⟨v,h⟩).trans (le_mul_of_one_le_left hd (le_add_of_nonneg_left (Nat.cast_nonneg _)))

open scoped ComplexConjugate
local notation "d" => Module.finrank ℚ K

/-- Conjugation symmetry makes the coordinates in an integral basis real. -/
private theorem real_coordinates :
    ∃ b : Fin d → 𝓞 K, ∀ z : (K →+* ℂ) → ℂ,
      (∀ σ, z (ComplexEmbedding.conjugate σ) = conj (z σ)) →
      ∃ r : Fin d → ℝ, ∀ σ : K →+* ℂ, ∑ i, (r i:ℂ) * σ (b i:K) = z σ := by
  classical
  let e : Fin d ≃ Module.Free.ChooseBasisIndex ℤ (𝓞 K) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_fin,Module.finrank_eq_card_basis (integralBasis K)])
  let b (i) := RingOfIntegers.basis K (e i)
  refine ⟨b,fun z hz => ?_⟩
  let B := canonicalEmbedding.latticeBasis K
  let c (i) := B.repr z (e i)
  have he (σ : K →+* ℂ) : ∑ i, c i * σ (b i:K) = z σ := by
    have h := congrFun (B.sum_repr z) σ
    rw [← e.sum_comp,Finset.sum_apply] at h
    simpa only [c,B,b,Pi.smul_apply,smul_eq_mul,canonicalEmbedding.latticeBasis_apply,
      integralBasis_apply,canonicalEmbedding.apply_at,RingOfIntegers.coe_eq_algebraMap] using h
  refine ⟨fun i => (c i).re,fun σ => ?_⟩
  have h := congrArg conj (he (ComplexEmbedding.conjugate σ))
  simp only [map_sum,map_mul,ComplexEmbedding.conjugate_coe_eq,hz,Complex.conj_conj] at h
  have hh := congrArg₂ (· + ·) (he σ) h
  simp only [← Finset.sum_add_distrib,← add_mul,Complex.add_conj,Complex.ofReal_mul,Complex.ofReal_ofNat,
    mul_assoc,← Finset.mul_sum,← two_mul] at hh
  exact mul_left_cancel₀ two_ne_zero hh

/-- A translate of the simplex with vertices zero and n times
each coordinate vector contains the whole unit cube. -/
private theorem simplex {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    ∃ (p : Fin (n+1) → ℝ) (y : Fin (n+1) → Fin n → ℤ), (∀ j, 0 ≤ p j) ∧
      (∑ j, p j) = 1 ∧ (∀ i, ∑ j, p j * (y j i:ℝ) = x i) ∧
      ∀ j i, |(y j i:ℝ) - x i| ≤ n := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  let w (i) := Int.fract (x i) / n
  have hw : ∑ i, w i ≤ 1 := by
    simp only [w,← Finset.sum_div,div_le_one hn']
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (Int.fract_lt_one (x i)).le)
  let p : Fin (n+1) → ℝ := Fin.cons (1 - ∑ i, w i) w
  let y (j : Fin (n+1)) (i : Fin n) := ⌊x i⌋ + if j = i.succ then (n:ℤ) else 0
  have hp : ∑ j, p j = 1 := by simp [p,Fin.sum_univ_succ]
  refine ⟨p,y,?_,hp,fun i => ?_,fun j i => ?_⟩
  · exact Fin.cases (sub_nonneg.mpr hw) (fun i => div_nonneg (Int.fract_nonneg _) hn'.le)
  · simp only [y,Int.cast_add,Int.cast_ite,Int.cast_natCast,Int.cast_zero,mul_add,Finset.sum_add_distrib,
      ← Finset.sum_mul,hp,one_mul,mul_ite,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,if_true]
    change (⌊x i⌋:ℤ) + w i * (n:ℝ) = x i
    rw [show w i * (n:ℝ) = Int.fract (x i) from div_mul_cancel₀ _ hn'.ne',Int.floor_add_fract]
  have h₁ := Int.floor_le (x i)
  have h₂ := Int.lt_floor_add_one (x i)
  have h₃ : (1:ℝ) ≤ n := Nat.one_le_cast.mpr hn
  simp only [y,Int.cast_add,Int.cast_ite,Int.cast_natCast,Int.cast_zero,abs_le]
  split <;> constructor <;> linarith only [h₁,h₂,h₃]

private theorem round_box :
    ∃ C : ℝ, 0 < C ∧ ∀ z : (K →+* ℂ) → ℂ, (∀ σ, z (ComplexEmbedding.conjugate σ) = conj (z σ)) →
      ∃ (p : Fin (d+1) → ℝ) (y : Fin (d+1) → 𝓞 K), (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧
        (∀ σ : K →+* ℂ, ∑ j, (p j:ℂ) * σ (y j:K) = z σ) ∧
        ∀ j (σ : K →+* ℂ), ‖σ (y j:K) - z σ‖ ≤ C := by
  obtain ⟨b,hb⟩ := real_coordinates K
  obtain ⟨C,hC⟩ := Finite.exists_le fun σ : K →+* ℂ => ∑ i, (d:ℝ) * ‖σ (b i:K)‖
  refine ⟨max 1 C,zero_lt_one.trans_le (le_max_left _ _),fun z hz => ?_⟩
  obtain ⟨r,hr⟩ := hb z hz
  obtain ⟨p,t,hp,hs,ht,hu⟩ := simplex Module.finrank_pos r
  let y (j) := ∑ i, (t j i : 𝓞 K) * b i
  have he (j) (σ : K →+* ℂ) : σ (y j:K) = ∑ i, (t j i:ℂ)*σ (b i:K) := by
    simp only [y,RingOfIntegers.coe_eq_algebraMap,map_sum,map_mul,map_intCast]
  refine ⟨p,y,hp,hs,fun σ => ?_,fun j σ => ?_⟩
  · simp only [he,Finset.mul_sum,← mul_assoc]
    rw [Finset.sum_comm,← hr]
    have hh (i) : ∑ j, (p j:ℂ) * (t j i:ℂ) = (r i:ℂ) := by exact_mod_cast ht i
    simp only [← Finset.sum_mul,hh]
  rw [he,← hr,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans ((hC σ).trans (le_max_right _ _)))
  rw [← sub_mul,norm_mul,← Complex.ofReal_intCast,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hu j i) (norm_nonneg _)

/-- Simultaneously realize conjugation-symmetric targets as expectations of
algebraic integers. The error at each embedding obeys its prescribed scale
on every draw, even those of probability zero. -/
theorem distribution :
    ∃ C : ℝ, 0 < C ∧ ∀ a : InfinitePlace K → ℝ, (∑ v, (v.mult:ℝ) * a v) = 0 →
      ∀ z : (K →+* ℂ) → ℂ, (∀ σ, z (ComplexEmbedding.conjugate σ) = conj (z σ)) →
      ∃ (p : Fin (d+1) → ℝ) (y : Fin (d+1) → 𝓞 K), (∀ j, 0 ≤ p j) ∧ (∑ j, p j) = 1 ∧
        (∀ σ : K →+* ℂ, ∑ j, (p j:ℂ) * σ (y j:K) = z σ) ∧
        ∀ j (σ : K →+* ℂ), ‖σ (y j:K) - z σ‖ ≤ C * Real.exp (a (InfinitePlace.mk σ)) := by
  obtain ⟨D,hD⟩ := unit_approx K
  obtain ⟨C,hC,h⟩ := round_box K
  refine ⟨C * Real.exp D,mul_pos hC (Real.exp_pos _),fun a ha z hz => ?_⟩
  obtain ⟨u,hu⟩ := hD a ha
  let v (σ : K →+* ℂ) := σ (u:K)
  have hn (σ) : v σ ≠ 0 := by simp [v]
  have hv (σ) : ‖v σ‖ ≤ Real.exp D * Real.exp (a (InfinitePlace.mk σ)) := by
    rw [← Real.exp_add,← Real.log_le_iff_le_exp (norm_pos_iff.mpr (hn σ))]
    exact sub_le_iff_le_add.mp (abs_le.mp (hu (InfinitePlace.mk σ))).2
  let w (σ) := z σ / v σ
  have hw (σ) : w (ComplexEmbedding.conjugate σ) = conj (w σ) := by
    simp only [w,hz,v,ComplexEmbedding.conjugate_coe_eq,map_div₀]
  have he (σ) : w σ * v σ = z σ := div_mul_cancel₀ _ (hn σ)
  obtain ⟨p,y,hp,hs,hm,hb⟩ := h w hw
  have hm' (j) (σ : K →+* ℂ) : σ (↑(y j * ↑u : 𝓞 K) : K) = σ (y j:K) * v σ := by
    simp only [v,RingOfIntegers.coe_eq_algebraMap,map_mul]
  refine ⟨p,fun j => y j * ↑u,hp,hs,fun σ => ?_,fun j σ => ?_⟩
  · simp only [hm',← mul_assoc,← Finset.sum_mul,hm,he]
  rw [hm',← he,← sub_mul,norm_mul,mul_assoc]
  exact mul_le_mul (hb j σ) (hv σ) (norm_nonneg _) hC.le

end
end ZilberPink.Spectrum.LatticeLift

/-!
## Integral lifts at distinguished embeddings

At one embedding above each infinite place the target is the given
element of the base field. At the others it is zero. A positive
average logarithmic tolerance absorbs the fixed lattice constant.
-/

namespace ZilberPink.Spectrum.TraceCover
open NumberField Module
open scoped ComplexConjugate
noncomputable section
variable (K L : Type*) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

/-- One finite law for each length and input scalar. -/
structure Rounding (B δ : ℝ) where
  start : ℕ
  mass : ℕ → K → Fin (finrank ℚ L + 1) → ℝ
  draw : ℕ → K → Fin (finrank ℚ L + 1) → 𝓞 L
  nonneg : ∀ n x j, 0 ≤ mass n x j
  sum : ∀ n x, ∑ j, mass n x j = 1
  mean : ∀ n x (v : InfinitePlace K) i,
    ∑ j, (mass n x j:ℂ) * lift L v i (draw n x j:L) = if i = first K L then v.embedding x else 0
  approx : ∀ n ≥ start, ∀ x (v : InfinitePlace K) j,
    ‖lift L v (first K L) (draw n x j:L) - v.embedding x‖ ≤ Real.exp (-B*n)
  other : ∀ n ≥ start, ∀ x (v : InfinitePlace K) i, i ≠ first K L →
    ∀ j, ‖lift L v i (draw n x j:L)‖ ≤ Real.exp (δ*n)
  finite : ∀ (m : ℕ) (H : ℝ), ∃ F : Finset (𝓞 L),
    ∀ n ≤ m, ∀ x, (∀ v : InfinitePlace K, v x ≤ H) → ∀ j, draw n x j ∈ F

variable [IsTotallyComplex K]

private def distinguished (v : InfinitePlace L) := ((index K L).symm v).2 = first K L

open Classical in
private def target (x : K) (σ : L →+* ℂ) :=
  if distinguished K L (InfinitePlace.mk σ) then σ (algebraMap K L x) else 0

private theorem target_conj (x : K) (σ : L →+* ℂ) :
    target K L x (ComplexEmbedding.conjugate σ) = conj (target K L x σ) := by
  simp only [target,InfinitePlace.mk_conjugate_eq,ComplexEmbedding.conjugate_coe_eq]
  by_cases hd : distinguished K L (InfinitePlace.mk σ) <;> simp [hd]

private theorem target_lift (x : K) (v : InfinitePlace K) (i : Fin (finrank K L)) :
    target K L x (lift L v i) = if i = first K L then v.embedding x else 0 := by
  simp only [target,distinguished,mk_lift,Equiv.symm_apply_apply,lift_algebraMap]

open Classical in
private def slope (B δ : ℝ) (v : InfinitePlace L) :=
  (B+δ)/(finrank K L:ℝ) - if distinguished K L v then B+δ else 0

private theorem slope_sum (B δ : ℝ) (n : ℕ) :
    ∑ v, (v.mult:ℝ) * (slope K L B δ v * n) = 0 := by
  classical
  letI := isTotallyComplex_of_algebra K L
  rw [← (index K L).sum_comp,Fintype.sum_prod_type]
  apply Finset.sum_eq_zero
  intro v _
  have hn : (finrank K L:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr finrank_pos.ne'
  simp only [IsTotallyComplex.mult_eq,slope,distinguished,Equiv.symm_apply_apply,← Finset.mul_sum,
    ← Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true,
    Finset.sum_const,Finset.card_fin,nsmul_eq_mul,
    mul_div_cancel₀ _ hn,sub_self,zero_mul,mul_zero]

/-- Choose a common degree and tolerances before choosing the length
or the input. Every draw is controlled at every embedding. -/
theorem exists_rounding {B δ : ℝ} (h : B < ((finrank K L:ℝ)-1)*δ) : Nonempty (Rounding K L B δ) := by
  classical
  obtain ⟨C,hC,hc⟩ := LatticeLift.distribution L
  choose p y hp hs hm he using fun n x => hc _ (slope_sum K L B δ n) _ (target_conj K L x)
  let r := (B+δ)/(finrank K L:ℝ)
  have hr : r < δ := (div_lt_iff₀ (Nat.cast_pos.mpr finrank_pos)).mpr (by linarith only [h])
  obtain ⟨N,hN⟩ := exists_nat_gt (Real.log C/(δ-r))
  have hbound (n : ℕ) (hn : N ≤ n) (t : ℝ) : C * Real.exp ((r-t)*n) ≤ Real.exp ((δ-t)*n) := by
    have ht := (div_lt_iff₀ (sub_pos.mpr hr)).mp (hN.trans_le (Nat.cast_le.mpr hn))
    rw [← Real.exp_log hC,← Real.exp_add,Real.exp_le_exp]
    linarith only [ht]
  refine ⟨⟨N,p,y,hp,hs,fun n x v i => (hm n x _).trans (target_lift K L x v i),
    fun n hn x v j => ?_,fun n hn x v i hi j => ?_,fun m H => ?_⟩⟩
  · have ht := he n x j (lift L v (first K L))
    simp only [target_lift,mk_lift,slope,distinguished,Equiv.symm_apply_apply,if_true] at ht
    exact ht.trans ((hbound n hn (B+δ)).trans_eq (by rw [show δ - (B+δ) = -B by ring]))
  · have ht := he n x j (lift L v i)
    simp only [target_lift,mk_lift,slope,distinguished,Equiv.symm_apply_apply,if_neg hi,sub_zero] at ht
    simpa only [sub_zero] using ht.trans (by simpa only [sub_zero] using hbound n hn 0)
  obtain ⟨T,hT⟩ := Finite.exists_le fun s : Fin (m+1) × InfinitePlace L =>
    C * Real.exp (slope K L B δ s.2 * s.1.val)
  have hf := (Embeddings.finite_of_norm_le L ℂ (T + max H 0)).preimage RingOfIntegers.coe_injective.injOn
  refine ⟨hf.toFinset,fun n hn x hx j => hf.mem_toFinset.mpr ⟨(y n x j).property,fun σ => ?_⟩⟩
  have ht : ‖target K L x σ‖ ≤ max H 0 := by
    unfold target
    split
    · exact (hx (InfinitePlace.mk (σ.comp (algebraMap K L)))).trans (le_max_left _ _)
    rw [norm_zero]
    exact le_max_right _ _
  have hu := (he n x j σ).trans (hT (⟨n,Nat.lt_succ_of_le hn⟩,InfinitePlace.mk σ))
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hu ht)

end
end ZilberPink.Spectrum.TraceCover
