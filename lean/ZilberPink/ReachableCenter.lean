import ZilberPink.ReachableRegion
import ZilberPink.FinePrime

/-!
# Using the same implicit rows at a new regular center
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Filter Coordinates MvPolynomial PrimeChart Separation
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x y : ℕ → Vec n}
    (N : MaximalSystem L u x) (hu : Tendsto u (L : Filter ℕ) atTop)

private theorem system_of_eq {s : Finset (Fin n)} {p : ℕ → PolyField n} (h : System L u x s p)
    (he : x =ᶠ[(L : Filter ℕ)] y) : System L u y s p :=
  ⟨h.low,(he.and h.zero).mono fun _ h => h.1 ▸ h.2,(he.and h.det).mono fun _ h => h.1 ▸ h.2⟩

include hu in
private theorem update_eq (a : ℕ) (z : Vec n) : Function.update x a z =ᶠ[(L : Filter ℕ)] x := by
  filter_upwards [hu.eventually (eventually_gt_atTop (u a))] with b hb
  exact Function.update_of_ne (fun h => by rw [h] at hb; exact lt_irrefl _ hb) _ _

/-- A one-index change lets us use the local sheet estimates at this point.
It does not identify the maximal system of a whole new sequence. -/
def atIndex (a : ℕ) (z : Vec n) (h : (atPoint (N.p a) z).det ≠ 0) :
    MaximalSystem L u (Function.update x a z) where
  s := N.s
  p := N.p
  system := system_of_eq N.system (update_eq hu a z).symm
  det b := by
    rcases eq_or_ne b a with rfl | hb
    · simpa using h
    rw [Function.update_of_ne hb]
    exact N.det b
  maximal := fun t q ht => N.maximal t q (system_of_eq ht (update_eq hu a z))

theorem atIndex_prime {a : ℕ} {z : Vec n} (h : (atPoint (N.p a) z).det ≠ 0)
    (hx : ∀ i ∈ N.s, eval (x a) (N.p a i) = 0) (hz : z ∈ PrimeChart.locus (N.prime a)) :
    (N.atIndex hu a z h).prime a = N.prime a :=
  (N.chart a).prime_eq_at_regular ((N.atIndex hu a z h).chart a) hx
    (by simpa only [Function.update_self] using hz)

open scoped Matrix.Norms.Elementwise

include hu in
theorem negligible_derivative_normalized {w : ℕ → Vec n} (hm : ∀ i, Moderate L u 0 (fun a => y a i))
    (hg : Gap L u 0 y) (hi : ∀ᶠ a in (L : Filter ℕ), (atPoint (N.p a) (y a)).det ≠ 0)
    (hy : NegligibleNorm L u 0 (fun a => y a - w a)) :
    NegligibleNorm L u 0 (fun a => fderiv ℂ (normalized (N.p a) (y a)) (w a) - ContinuousLinearMap.id ℂ (Vec n)) := by
  have hu : (0:ℝ) ≤ 0 ∧ Tendsto u (L : Filter ℕ) atTop := ⟨le_rfl,hu⟩
  let A := fun a => atPoint (N.p a) (y a)
  let B := fun a => atPoint (N.p a) (w a)
  have ht (i j) := ((N.low_jac hu.2).entry i j).eval hu hm ((negligibleNorm_vec hu).mp hy)
  have hf : ¬ Negligible L u 0 (fun a => (A a).det) := by
    apply not_negligible_of_gap hi
    have he := hg _ ((N.low_jac hu.2).det hu.2)
    simp only [RingHom.map_det] at he
    exact he
  have hA := moderate_inv hu (A := A) (fun i j => (ht i j).1) (inv_of_not_negligible hf).2
  have hd := negligible_matMul_right hu (A := fun a => (A a)⁻¹) (B := fun a => A a - B a)
    hA (fun i j => (ht i j).2)
  have hz : NegligibleNorm L u 0 (fun a => (A a)⁻¹ * (A a - B a)) :=
    negligibleNorm_pi hu fun i => (negligibleNorm_vec hu).mpr (hd i)
  let H := LinearMap.toContinuousLinearMap (asOperator (n := n))
  have he := (ModerateNorm.of_tendsto hu (tendsto_const_nhds (x := H))).apply_small hu hz
  apply he.of_le
  filter_upwards [hi] with a hi
  have h₁ : asOperator (1 : Matrix (Fin n) (Fin n) ℂ) = ContinuousLinearMap.id ℂ (Vec n) :=
    ContinuousLinearMap.ext Matrix.one_mulVec
  change ‖_ - _‖ ≤ ‖asOperator ((A a)⁻¹ * (A a - B a))‖
  rw [mul_sub,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hi),map_sub,h₁,norm_sub_rev]
  rw [fderiv_normalized]

end
end ZilberPink.Precision.Locus.MaximalSystem
