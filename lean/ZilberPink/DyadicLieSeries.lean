import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Transfer of polynomial identities on arcs with rational Taylor coefficients

The two coefficient fields carry their own topologies. Absolute
convergence on each prescribed domain gives a common Cauchy product.
Local vanishing on either side forces all rational coefficients to vanish.
-/

namespace ZilberPink.RationalSeries

open Filter Set MvPolynomial
open scoped Topology

variable {K L : Type*} [NontriviallyNormedField K] [CharZero K]
  [NontriviallyNormedField L] [CharZero L]
  {U : Set K} {V : Set L}

def Expands (U : Set K) (f : K → K) (a : ℕ → ℚ) : Prop :=
  ∀ t ∈ U, HasSum (fun n => t ^ n * (a n : K)) (f t) ∧
    Summable (fun n => ‖t ^ n * (a n : K)‖)

namespace Expands

variable {f g : K → K} {a b : ℕ → ℚ}

omit [CharZero K] in
theorem series (h : Expands U f a) (hu : U ∈ 𝓝 0) :
    HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars K (fun n => (a n : K))) 0 := by
  rw [hasFPowerSeriesAt_iff]
  filter_upwards [hu] with t ht
  simpa only [FormalMultilinearSeries.coeff_ofScalars,smul_eq_mul,zero_add] using (h t ht).1

theorem zero (h : Expands U f a) (hu : U ∈ 𝓝 0) (hf : ∀ᶠ t in 𝓝 0, f t = 0) :
    ∀ n, a n = 0 := by
  have hz : Expands U (fun _ => (0 : K)) (fun _ => 0) := by
    intro t _
    simp
  have he := (h.series hu).eq_formalMultilinearSeries_of_eventually (hz.series hu) hf
  intro n
  have he' := congrArg (fun p : FormalMultilinearSeries K K K => p.coeff n) he
  simpa only [FormalMultilinearSeries.coeff_ofScalars,Rat.cast_zero,Rat.cast_eq_zero] using he'

omit [CharZero K] in
theorem const (c : ℚ) : Expands U (fun _ => (c : K)) (fun n => if n = 0 then c else 0) := by
  intro t _
  have he (n : ℕ) : t ^ n * ((if n = 0 then c else 0 : ℚ) : K) =
      if n = 0 then (c : K) else 0 := by
    by_cases h : n = 0 <;> simp [h]
  simp_rw [he]
  refine ⟨hasSum_ite_eq 0 _,?_⟩
  simpa only [apply_ite,norm_zero] using (hasSum_ite_eq 0 ‖(c : K)‖).summable

theorem add (hf : Expands U f a) (hg : Expands U g b) :
    Expands U (fun t => f t + g t) (fun n => a n + b n) := by
  intro t ht
  obtain ⟨h,h'⟩ := hf t ht
  obtain ⟨k,k'⟩ := hg t ht
  simp only [Rat.cast_add,mul_add]
  exact ⟨h.add k, Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun _ => norm_add_le _ _) (h'.add k')⟩

theorem mul (hf : Expands U f a) (hg : Expands U g b) :
    Expands U (fun t => f t * g t) (fun n => ∑ j ∈ Finset.range (n+1), a j * b (n-j)) := by
  intro t ht
  obtain ⟨h,h'⟩ := hf t ht
  obtain ⟨k,k'⟩ := hg t ht
  have he (n : ℕ) : t ^ n * ((∑ j ∈ Finset.range (n+1), a j * b (n-j) : ℚ) : K) =
      ∑ j ∈ Finset.range (n+1), (t ^ j * (a j : K)) * (t ^ (n-j) * (b (n-j) : K)) := by
    rw [Rat.cast_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Rat.cast_mul,show t ^ n = t ^ j * t ^ (n-j) by
      rw [← pow_add,Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]]
    ac_rfl
  simp_rw [he]
  rw [← h.tsum_eq,← k.tsum_eq]
  let F := fun n => t ^ n * (a n : K)
  let G := fun n => t ^ n * (b n : K)
  exact ⟨hasSum_sum_range_mul_of_summable_norm' (f := F) (g := G) h' h.summable k' k.summable,
    summable_norm_sum_mul_range_of_summable_norm (f := F) (g := G) h' k'⟩

end Expands

def Common (U : Set K) (V : Set L) (f : K → K) (g : L → L) : Prop :=
  ∃ a : ℕ → ℚ, Expands U f a ∧ Expands V g a

namespace Common

variable {f f' : K → K} {g g' : L → L}

omit [CharZero K] [CharZero L] in
theorem symm (h : Common U V f g) : Common V U g f := by
  obtain ⟨a,h,k⟩ := h
  exact ⟨a,k,h⟩

omit [CharZero L] in
theorem transfer (h : Common U V f g) (hu : U ∈ 𝓝 0) (hf : ∀ᶠ t in 𝓝 0, f t = 0) :
    ∀ t ∈ V, g t = 0 := by
  obtain ⟨a,h,k⟩ := h
  intro t ht
  rw [← (k t ht).1.tsum_eq]
  simp only [h.zero hu hf,Rat.cast_zero,mul_zero,tsum_zero]

omit [CharZero K] [CharZero L] in
theorem const (c : ℚ) : Common U V (fun _ => (c : K)) (fun _ => (c : L)) :=
  ⟨_,Expands.const c,Expands.const c⟩

theorem add (h : Common U V f g) (h' : Common U V f' g') :
    Common U V (fun t => f t + f' t) (fun t => g t + g' t) := by
  obtain ⟨a,h,k⟩ := h
  obtain ⟨b,h',k'⟩ := h'
  exact ⟨_,h.add h',k.add k'⟩

theorem mul (h : Common U V f g) (h' : Common U V f' g') :
    Common U V (fun t => f t * f' t) (fun t => g t * g' t) := by
  obtain ⟨a,h,k⟩ := h
  obtain ⟨b,h',k'⟩ := h'
  exact ⟨_,h.mul h',k.mul k'⟩

theorem polynomial {ι : Type*} {F : K → ι → K} {G : L → ι → L}
    (h : ∀ i, Common U V (fun t => F t i) (fun t => G t i)) (p : MvPolynomial ι ℚ) :
    Common U V (fun t => eval₂ (algebraMap ℚ K) (F t) p)
      (fun t => eval₂ (algebraMap ℚ L) (G t) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [eval₂_C,eq_ratCast] using const (U := U) (V := V) c
  | add p q hp hq => simpa only [eval₂_add] using hp.add hq
  | mul_X p i hp => simpa only [eval₂_mul,eval₂_X] using hp.mul (h i)

end Common
end ZilberPink.RationalSeries
