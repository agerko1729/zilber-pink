import ZilberPink.DyadicLieArc
import ZilberPink.DyadicLieUnits
import ZilberPink.AKSpan

/-!
# Polynomial tangents at finite index in the local group

Each integral Lie direction gives a convergent arc of local
points through the identity. Raising this arc to a fixed
positive power passes to any given finite-index subgroup.
-/

namespace ZilberPink.Coordinates.PadicLie

open Set Filter RationalSeries NormedSpace MvPolynomial DyadicOrbit.MatrixRows
open scoped Topology
noncomputable section

variable {r p : ℕ} [Fact p.Prime] {G : Set (Mat r)}

theorem eventually_arc_mem (hG : RationalGroup G) {X : Square r ℤ}
    (hx : X.map (Int.castRingHom ℂ) ∈ lieSpace hG) :
    ∀ᶠ t in 𝓝 (0 : ℚ_[p]), ∃ g ∈ group hG p, inField g = arc X t := by
  have hc := continuousAt_arc (p := p) X
  rw [ContinuousAt,arc_zero] at hc
  filter_upwards [hc.eventually eventually_inField,disk_mem] with t ht hu
  obtain ⟨g,hg⟩ := ht
  refine ⟨g,?_,hg⟩
  change inField g ∈ RationalLocus.points ℚ_[p] G
  refine ⟨((Matrix.isUnit_iff_isUnit_det _).mp (IsUnit.map inField (isUnit_iff_exists_inv.mpr ⟨g⁻¹,by simp⟩))).ne_zero,?_⟩
  intro q hq
  rw [hg]
  let F := fun z : ℂ => coordinates (exp (z • X.map (Int.castRingHom ℂ)))
  let T := fun u : ℚ_[p] => coordinates (arc X u)
  have he := Common.polynomial (F := F) (G := T) (fun ij => common X ij.1 ij.2) q
  exact he.transfer univ_mem (Eventually.of_forall fun z => hq _ (hG.exp_smul_mem hx z)) t hu

theorem deriv_arc (X : Square r ℤ) (i j : Fin r) :
    HasDerivAt (fun t : ℚ_[p] => arc X t i j) (X i j : ℚ_[p]) 0 := by
  have hd := ((expands_arc (p := p) X i j).series disk_mem).hasDerivAt
  simpa [FormalMultilinearSeries.ofScalars_apply_eq,coeff] using hd

private theorem deriv_pow {K : Type*} [NontriviallyNormedField K]
    {f : K → Square r K} {X : Square r K} (h₀ : f 0 = 1)
    (hd : ∀ i j, HasDerivAt (fun t => f t i j) (X i j) 0) (n : ℕ) (i j : Fin r) :
    HasDerivAt (fun t => (f t ^ n) i j) (((n : K) • X) i j) 0 := by
  induction n generalizing j with
  | zero => simpa using hasDerivAt_const (0 : K) ((1 : Square r K) i j)
  | succ n ih =>
    have h : HasDerivAt (fun t => (f t ^ (n+1)) i j)
        (((n : K) • X * f 0 + (f 0 ^ n) * X) i j) 0 := by
      simp only [pow_succ,Matrix.add_apply,Matrix.mul_apply,← Finset.sum_add_distrib]
      exact HasDerivAt.fun_sum fun k _ => (ih k).fun_mul (hd k j)
    simpa only [h₀,one_pow,one_mul,mul_one,Nat.cast_add,Nat.cast_one,add_smul,one_smul] using h

private theorem eval_deriv {K I : Type*} [NontriviallyNormedField K] [Fintype I]
    (q : MvPolynomial I K) {f : K → I → K} {v : I → K}
    (hd : ∀ i, HasDerivAt (fun t => f t i) (v i) 0) :
    HasDerivAt (fun t => eval (f t) q) (Arithmetic.diffTest q (f 0) v) 0 := by
  induction q using MvPolynomial.induction_on with
  | C c => simp only [eval_C,Arithmetic.diffTest_C]; exact hasDerivAt_const _ _
  | add p q hp hq => simp only [map_add,Arithmetic.diffTest_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul,eval_X,Arithmetic.diffTest_mul,Arithmetic.diffTest_X]; exact hp.mul (hd i)

theorem integral_tangent (hG : RationalGroup G) {H : Subgroup (IntegralUnit r p)}
    (hi : H.relIndex (group hG p) ≠ 0) {X : Square r ℤ}
    (hx : X.map (Int.castRingHom ℂ) ∈ lieSpace hG) :
    X.map (Int.castRingHom ℚ_[p]) ∈ Arithmetic.matrixTangent (inField '' (H : Set (IntegralUnit r p))) := by
  let n := (H.relIndex (group hG p)).factorial
  let F := fun t : ℚ_[p] => arc X t ^ n
  have h₀ : F 0 = 1 := by simp [F,arc_zero]
  have hm : ∀ᶠ t in 𝓝 0, F t ∈ inField '' (H : Set (IntegralUnit r p)) := by
    filter_upwards [eventually_arc_mem hG hx] with t ht
    obtain ⟨g,hg,he⟩ := ht
    have hg' : g ^ n ∈ H ⊓ group hG p :=
      Subgroup.pow_mem_of_relIndex_ne_zero_of_dvd hi hg (fun m hm hle => Nat.dvd_factorial hm hle)
    exact ⟨g ^ n,hg'.1,by rw [map_pow,he]⟩
  let Y := (n : ℚ_[p]) • X.map (Int.castRingHom ℚ_[p])
  have hd (i : Fin (r*r)) : HasDerivAt (fun t => Arithmetic.entries (F t) i) (Arithmetic.entries Y i) 0 :=
    deriv_pow (arc_zero X) (deriv_arc X) n _ _
  have hy : Y ∈ Arithmetic.matrixTangent (inField '' (H : Set (IntegralUnit r p))) := by
    apply Arithmetic.tangent_iff_entries.mpr
    intro q hq
    have he : (fun t => eval (Arithmetic.entries (F t)) q) =ᶠ[𝓝 0] fun _ => 0 :=
      hm.mono fun _ ht => hq _ ht
    have hh := (eval_deriv (f := fun t => Arithmetic.entries (F t)) q hd).deriv
    rwa [h₀,he.deriv_eq,deriv_const,eq_comm] at hh
  have hn : (n : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  simpa only [Y,smul_smul,inv_mul_cancel₀ hn,one_smul] using
    (Arithmetic.matrixTangent _).smul_mem (n : ℚ_[p])⁻¹ hy

end
end ZilberPink.Coordinates.PadicLie
