import ZilberPink.DyadicIndexPowers
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Uniform control of derivatives on dyadic lattices

A differentiable local arc whose integer times act by the
powers of a group element has a scaled derivative in every
stable lattice containing the initial vector. The scale is
independent of the lattice and of the arc.
-/

namespace ZilberPink.DyadicOrbit.Action

open Set Filter ShortRows Module
open scoped Topology
noncomputable section
local notation "R" => ℤ_[2]
local notation "K" => ℚ_[2]

variable {Γ : Type} [Group Γ] {q : ℕ}

def inField (x : Space q) : Fin q → K := fun i => algebraMap R K (x i)

theorem inField_injective : Function.Injective (inField (q := q)) :=
  fun _ _ h => funext fun i => Subtype.ext (congrFun h i)

theorem closed_lattice (D : Submodule R (Space q)) : IsClosed (inField '' (D : Set (Space q))) := by
  letI : Module.Free R D := Module.Free.of_basis (Submodule.basisOfPid (Pi.basisFun R (Fin q)) D).2
  let b := finBasis R D
  let u := fun x : Fin (finrank R D) → R => ∑ i, x i • (b i).val
  have he : range u = (D : Set (Space q)) := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact D.sum_mem fun i _ => D.smul_mem _ (b i).property
    intro hy
    let v := (⟨y,hy⟩ : D)
    refine ⟨b.repr v,?_⟩
    simpa only [map_sum,map_smul] using congrArg D.subtype (b.sum_repr v)
  have hc : Continuous u := by unfold u; fun_prop
  have hf : Continuous (inField (q := q)) :=
    continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)
  rw [← he]
  exact ((isCompact_range hc).image hf).isClosed

def derivativeScale (q : ℕ) := 4 * periodBound q

theorem derivativeScale_ne (q : ℕ) : derivativeScale q ≠ 0 :=
  mul_ne_zero (by decide) (Nat.factorial_ne_zero _)

private theorem scaled_slope {f : K → K} {v : K} (h : HasDerivAt f v 0) (c : K) :
    Tendsto (fun k : ℕ => ((2:K)^k)⁻¹ * (f (c*2^k) - f 0)) atTop (𝓝 (c*v)) := by
  have hd : HasDerivAt (fun t => f (c*t)) (c*v) 0 := by
    have he : HasDerivAt f v (c*(0:K)) := by simpa using h
    simpa only [Function.comp_def,id_eq,mul_one,mul_comm] using (he.comp 0 ((hasDerivAt_id (0:K)).const_mul c))
  have ht : Tendsto (fun k : ℕ => (2:K)^k) atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨tendsto_pow_atTop_nhds_zero_of_norm_lt_one Padic.norm_p_lt_one,
      Eventually.of_forall fun k => pow_ne_zero k (by norm_num)⟩
  simpa only [Function.comp_def,zero_add,mul_zero,smul_eq_mul] using hd.tendsto_slope_zero.comp ht

theorem scaled_derivative (A : Action Γ (Space q)) {D : Submodule R (Space q)} (h : A.Stable D)
    (g : Γ) {x : Space q} (hx : x ∈ D) {F : K → Fin q → K} {z : Space q}
    (he : ∀ n : ℕ, F ((n:K)*4) = inField (A.ρ (g^n) x))
    (hd : ∀ i, HasDerivAt (fun t => F t i) (inField z i) 0) :
    (derivativeScale q : R) • z ∈ D := by
  let c := (derivativeScale q : K)
  let u := fun k : ℕ => ((2:K)^k)⁻¹ • (F (c*2^k) - F 0)
  have ht : Tendsto u atTop (𝓝 (inField ((derivativeScale q : R) • z))) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    change Tendsto _ _ (𝓝 (algebraMap R K ((derivativeScale q:R) * z i)))
    rw [map_mul,map_natCast]
    exact scaled_slope (hd i) c
  have h₀ : F 0 = inField x := by simpa using he 0
  have hu (k : ℕ) : u k ∈ inField '' (D : Set (Space q)) := by
    obtain ⟨y,hy,hy'⟩ := A.power_on_stable h g k x hx
    refine ⟨(2:R) • y,D.smul_mem _ hy,?_⟩
    have hs : c*2^k = ((periodBound q * 2^k : ℕ) : K)*4 := by
      simp only [c,derivativeScale,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
      ring
    unfold u
    rw [hs,he,hy',h₀]
    funext i
    simp only [inField,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,Pi.add_apply,map_mul,map_ofNat,map_add,map_pow,
      add_sub_cancel_left,pow_succ,← mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ (show (2:K) ≠ 0 by norm_num)),one_mul]
  obtain ⟨y,hy,he⟩ := (closed_lattice D).mem_of_tendsto ht (Eventually.of_forall hu)
  exact inField_injective he ▸ hy

end
end ZilberPink.DyadicOrbit.Action
