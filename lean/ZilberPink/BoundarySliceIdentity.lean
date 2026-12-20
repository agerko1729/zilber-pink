import ZilberPink.RealCMConjugates
import ZilberPink.DefinedOverAlgebraics
import Mathlib.RingTheory.Nullstellensatz

/-! A polynomial identity over the algebraic numbers from finitely many slices of a coordinate boundary. -/

namespace ZilberPink.Legendre.RealCM.Boundary

open MvPolynomial Coordinates
noncomputable section
variable {k : ℕ}

/-- All complex points satisfying the polynomial equations on the input. -/
def hull (A : Set (Vec k)) : Set (Vec k) :=
  {x | ∀ p : Poly k, (∀ y ∈ A, eval y p = 0) → eval x p = 0}

theorem subset_hull (A : Set (Vec k)) : A ⊆ hull A := fun x hx _ he => he x hx

private theorem power_eq_mul {K : Type} [Field K] [IsAlgClosed K] {B : Set (Fin k → K)}
    {a b : MvPolynomial (Fin k) K}
    (h : ∀ y ∈ zeroLocus K (vanishingIdeal K B), eval y a = 0 → eval y b = 0) :
    ∃ (N : ℕ) (q : MvPolynomial (Fin k) K), ∀ y ∈ B, eval y b ^ N = eval y a * eval y q := by
  let I := vanishingIdeal K B ⊔ Ideal.span {a}
  have hz : b ∈ vanishingIdeal K (zeroLocus K I) := by
    intro y hy
    have hi : Ideal.span {a} ≤ I := le_sup_right
    exact h y (zeroLocus_anti_mono le_sup_left hy) (hy a (hi (Ideal.subset_span rfl)))
  rw [vanishingIdeal_zeroLocus_eq_radical] at hz
  obtain ⟨N,hN⟩ := hz
  obtain ⟨u,hu,v,hv,he⟩ := Submodule.mem_sup.mp hN
  obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp hv
  refine ⟨N,q,fun y hy => ?_⟩
  rw [← map_pow,← he,map_add,show eval y u = 0 from hu y hy,zero_add,map_mul]

local notation "K" => algebraicClosure ℚ ℂ
local notation "ι" => algebraMap K ℂ

/-- Algebraic points on the boundary suffice for the identity. -/
theorem slice_identity_of_algebraic_points {A : Set (Vec k)} (ha : ∀ x ∈ A, ∀ i, IsAlgebraic ℚ (x i))
    {j : Fin k} {S : Finset (Fin k × ℂ)}
    (hs : ∀ x ∈ hull A, (∀ i, IsAlgebraic ℚ (x i)) → x j = 0 → ∃ t ∈ S, x t.1 = t.2) :
    ∃ (T : Finset (Fin k × ℂ)) (N : ℕ) (q : Poly k), T ⊆ S ∧ (∀ t ∈ T, IsAlgebraic ℚ t.2) ∧
      (∀ u, IsAlgebraic ℚ (q.coeff u)) ∧ ∀ x ∈ A, (∏ t ∈ T, (x t.1 - t.2)) ^ N = x j * eval x q := by
  classical
  let T := S.filter (fun t => IsAlgebraic ℚ t.2)
  let B := {y : Fin k → K | ι ∘ y ∈ A}
  have hh (y : Fin k → K) (hy : y ∈ zeroLocus K (vanishingIdeal K B)) : ι ∘ y ∈ hull A := by
    intro p hp
    apply (Module.forall_dual_apply_eq_zero_iff K _).mp
    intro f
    obtain ⟨q,hq,_⟩ := Arithmetic.exists_diffTest_of_linear f p
    have hq' : q ∈ vanishingIdeal K B := by
      intro z hz
      change eval z q = 0
      rw [hq,hp _ hz,map_zero]
    exact (hq y).symm.trans (hy q hq')
  let c (t : Fin k × ℂ) : K :=
    if h : IsAlgebraic ℚ t.2 then ⟨t.2,mem_algebraicClosure_iff.mpr h⟩ else 0
  have hc (t) (ht : t ∈ T) : ι (c t) = t.2 := by
    rw [show c t = _ from dif_pos (Finset.mem_filter.mp ht).2]
    rfl
  let b : MvPolynomial (Fin k) K := ∏ t ∈ T, (X t.1 - C (c t))
  have hb (y : Fin k → K) : ι (eval y b) = ∏ t ∈ T, ((ι ∘ y) t.1 - t.2) := by
    simp only [b,map_prod,map_sub,eval_X,eval_C,Function.comp_apply]
    exact Finset.prod_congr rfl fun t ht => by rw [hc t ht]
  have hz (y : Fin k → K) (hy : y ∈ zeroLocus K (vanishingIdeal K B)) (hj : eval y (X j) = 0) :
      eval y b = 0 := by
    have hya (i) : IsAlgebraic ℚ ((ι ∘ y) i) := mem_algebraicClosure_iff.mp (y i).property
    rw [eval_X] at hj
    obtain ⟨t,ht,he⟩ := hs _ (hh y hy) hya (by rw [Function.comp_apply,hj,map_zero])
    have ht' : t ∈ T := Finset.mem_filter.mpr ⟨ht,he ▸ hya t.1⟩
    apply (ι).injective
    rw [hb,map_zero]
    exact Finset.prod_eq_zero ht' (sub_eq_zero.mpr he)
  haveI : IsAlgClosed K := (algebraicClosure.isAlgClosure ℚ ℂ).1
  obtain ⟨N,q,hq⟩ := power_eq_mul hz
  refine ⟨T,N,q.map ι,Finset.filter_subset _ _,fun _ ht => (Finset.mem_filter.mp ht).2,Chow.algebraic_map q,?_⟩
  intro x hx
  let y : Fin k → K := fun i => ⟨x i,mem_algebraicClosure_iff.mpr (ha x hx i)⟩
  have he := congrArg ι (hq y hx)
  rw [map_pow,hb,map_mul,eval_X] at he
  change (∏ t ∈ T, ((ι ∘ y) t.1 - t.2)) ^ N = ι (y j) * eval (ι ∘ y) (q.map ι)
  rwa [eval_map,← eval₂_comp]

theorem slice_identity {A : Set (Vec k)} (ha : ∀ x ∈ A, ∀ i, IsAlgebraic ℚ (x i))
    {j : Fin k} {S : Finset (Fin k × ℂ)} (hs : ∀ x ∈ hull A, x j = 0 → ∃ t ∈ S, x t.1 = t.2) :
    ∃ (T : Finset (Fin k × ℂ)) (N : ℕ) (q : Poly k), T ⊆ S ∧ (∀ t ∈ T, IsAlgebraic ℚ t.2) ∧
      (∀ u, IsAlgebraic ℚ (q.coeff u)) ∧ ∀ x ∈ A, (∏ t ∈ T, (x t.1 - t.2)) ^ N = x j * eval x q :=
  slice_identity_of_algebraic_points ha fun x hx _ => hs x hx

theorem isClosed_hull (A : Set (Vec k)) : IsClosed (hull A) := by
  unfold hull
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun p => isClosed_iInter fun _ => isClosed_eq p.continuous_eval continuous_const

theorem identity_on_hull {A : Set (Vec k)} {j : Fin k} {T : Finset (Fin k × ℂ)} {N : ℕ} {q : Poly k}
    (h : ∀ x ∈ A, (∏ t ∈ T, (x t.1 - t.2)) ^ N = x j * eval x q) :
    ∀ x ∈ hull A, (∏ t ∈ T, (x t.1 - t.2)) ^ N = x j * eval x q := by
  let p := (∏ t ∈ T, (X t.1 - C t.2)) ^ N - X j * q
  have he (x : Vec k) : eval x p = 0 ↔ (∏ t ∈ T, (x t.1 - t.2)) ^ N = x j * eval x q := by
    simp only [p,map_sub,map_pow,map_prod,map_mul,eval_X,eval_C,sub_eq_zero]
  exact fun x hx => (he x).mp (hx p fun y hy => (he y).mpr (h y hy))

/-- After discarding all slices with transcendental constants, the remaining ones still cover the complex boundary. -/
theorem algebraic_slices {A : Set (Vec k)} (ha : ∀ x ∈ A, ∀ i, IsAlgebraic ℚ (x i))
    {j : Fin k} {S : Finset (Fin k × ℂ)}
    (hs : ∀ x ∈ hull A, (∀ i, IsAlgebraic ℚ (x i)) → x j = 0 → ∃ t ∈ S, x t.1 = t.2) :
    ∀ x ∈ hull A, x j = 0 → ∃ t ∈ S, IsAlgebraic ℚ t.2 ∧ x t.1 = t.2 := by
  obtain ⟨T,N,q,hT,ht,_,he⟩ := slice_identity_of_algebraic_points ha hs
  intro x hx hj
  have hh := identity_on_hull he x hx
  rw [hj,zero_mul] at hh
  have hz : (∏ t ∈ T, (x t.1 - t.2)) = 0 := by
    by_contra hn
    exact pow_ne_zero _ hn hh
  obtain ⟨t,hu,hx'⟩ := Finset.prod_eq_zero_iff.mp hz
  exact ⟨t,hT hu,ht t hu,sub_eq_zero.mp hx'⟩

end
end ZilberPink.Legendre.RealCM.Boundary
