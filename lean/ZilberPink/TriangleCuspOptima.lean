import ZilberPink.TriangleCuspSurface
import ZilberPink.ABZPowers

/-!
# Nonarithmetic inputs with three independent elliptic classes

For injective regular Legendre coordinates the positive-dimensional
drops are bounded at generic orbit dimension at most three. On a
stable model with arithmetic coordinates this proves finiteness for
every nonarithmetic irreducible input of such orbit dimension. In
particular no further condition on the envelope of a nonarithmetic
curve in the third power is needed.

For related results on curves in powers of Y(1), see Pila, *On a
modular Fermat equation*, Theorem 1.4, and Aslanyan, Eterović and
Fowler, arXiv:2509.03160, Theorem 1.1.
-/

namespace ZilberPink.Legendre.Factors

open Set Coordinates ModelObj AffineLine
noncomputable section

variable {I : Type} [Finite I] {S : ModelObj} {f : I → S.X → Space twice} {W : WeightedVariation S.M 1}
    (P : Parameters W (values f)) (hf : ∀ i, S.M.RegularInCharts line.M (f i))
    (hi : Function.Injective (values f)) {Y : Subvariety S.X}
include P hf hi

theorem Parameters.positive_drops_of_domain_le_three (ha : W.V.data.a Y ≤ 3) :
    W.V.BoundsPositiveDrops Y := by
  by_cases h : W.V.data.a Y ≤ 2
  · exact (Variation.boundsDrops_of_finite (P.finite_optima_of_domain_le_two hf h)).positive
  by_cases hd : sdim Y = 2
  · exact TriangleCusp.surface_positive_drops P hf hi hd (by omega)
  refine ⟨∅,isClosed_empty,Y.isIrreducible.nonempty.empty_ssubset,fun Z hz hp ht => ?_⟩
  have hz' := sdim_strictMono S.smooth.1 (lt_of_le_of_ne hz (fun he => ht.ne (congrArg W.V.data.e he)))
  let b := Classical.arbitrary origin.X
  have h₁ := P.dimension_le (D:=origin) (S.M.regular_const origin.M b) hf (fun _ _ h => hi (Prod.mk.inj h).2) Z
  rw [origin_dimension,zero_add] at h₁
  simp only [Variation.source_defect_sdim] at ht
  omega

variable (hS : S.M.StableOverAlgebraics) (he : ∀ (σ : ArithmeticAut) x, values f (hS.act σ x) = σ ∘ values f x)
include he

theorem Parameters.finite_nonarithmetic_of_domain_le_three
    (hn : ¬ Chow.DefinedOverAlgebraics S.M.chow (Y : Set S.X)) (ha : W.V.data.a Y ≤ 3) :
    (optima W.V.data.e (inside (Y : Set S.X))).Finite := by
  have h := P.arithmeticSpecials hS he
  apply P.finite_optima_of_boundsDrops hf _ ha
  apply h.of_positive_envelope hS hn
  apply P.positive_drops_of_domain_le_three hf hi
  rwa [h.domain_envelope hS]

omit P hf hi he

theorem values_ordinary_injective (k : ℕ) : Function.Injective (values (externalMap origin line axis k)) := by
  intro x y h
  apply external_injective origin line k injective_axis_gain
  exact Prod.ext (Subsingleton.elim ..) h

variable (k : ℕ) (Y : Subvariety (origin.power line k).X)

theorem ordinary_positive_drops_of_domain_le_three (ha : (origin.joint line standard k).V.data.a Y ≤ 3) :
    (origin.joint line standard k).V.BoundsPositiveDrops Y :=
  (standardParameters.power origin line k).positive_drops_of_domain_le_three
    (external_regular origin line k regular_axis_gain) (values_ordinary_injective k) ha

theorem ordinary_finite_nonarithmetic_le_three
    (hn : ¬ Chow.DefinedOverAlgebraics (origin.power line k).M.chow (Y : Set (origin.power line k).X))
    (ha : (origin.joint line standard k).V.data.a Y ≤ 3) :
    (optima (origin.joint line standard k).V.data.e (inside (Y : Set (origin.power line k).X))).Finite :=
  (standardParameters.power origin line k).finite_nonarithmetic_of_domain_le_three
    (external_regular origin line k regular_axis_gain) (values_ordinary_injective k)
    (origin.power_stable line origin_stable stable_line k) (external_act origin line origin_stable stable_line values_axis_act k)
    hn ha

theorem cube_finite_nonarithmetic (Z : Subvariety (origin.power line 3).X)
    (hn : ¬ Chow.DefinedOverAlgebraics (origin.power line 3).M.chow (Z : Set (origin.power line 3).X)) :
    (optima (origin.joint line standard 3).V.data.e (inside (Z : Set (origin.power line 3).X))).Finite :=
  ordinary_finite_nonarithmetic_le_three 3 Z hn
    (((origin.joint line standard 3).V.domain_mono (le_whole Z)).trans_eq (standard_power_domain origin 3))

end
end ZilberPink.Legendre.Factors
