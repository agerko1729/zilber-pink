import ZilberPink.ArithmeticGainThree
import ZilberPink.AndreParametersPowers

/-!
# Arithmetic envelopes in powers of the Legendre line

Away from a proper closed subset of an input with special arithmetic envelope,
no source defect can drop. This gives finiteness on all such curves, and
on all such inputs of orbit dimension at most three.
-/

namespace ZilberPink.Legendre.Factors

open Set Coordinates AffineLine
noncomputable section

variable {I : Type} [Finite I] {S D : ModelObj} {f : I → S.X → Space twice}
    {g : S.X → D.X} {W : WeightedVariation S.M 1} (P : Parameters W (values f))
    (hg : S.M.RegularInCharts D.M g) (hf : ∀ i, S.M.RegularInCharts line.M (f i))
    (hi : Function.Injective (fun x => (g x,values f x)))
    (hS : S.M.StableOverAlgebraics) (he : ∀ (σ : ArithmeticAut) x, values f (hS.act σ x) = σ ∘ values f x)

include P he in
theorem Parameters.arithmeticSpecials : W.V.ArithmeticSpecials :=
  fun _ h => P.special_defined hS he S.smooth h

include P hg hf hi he in
theorem Parameters.boundsDrops_of_envelope {Y : Subvariety S.X}
    (hY : sdim (whole D.X) + W.V.data.a Y ≤ sdim (hS.envelope Y)) : W.V.BoundsDrops Y := by
  have h := P.arithmeticSpecials hS he
  apply h.of_envelope hS
  apply Variation.BoundsDrops.arithmetic
  apply Variation.boundsDrops_of_min
  intro Z _
  have ht := P.dimension_le hg hf hi Z
  simp only [Variation.source_defect_sdim,h.domain_envelope hS]
  omega

theorem regular_axis_gain (i : Fin 1) : line.M.RegularInCharts line.M (axis i) := line.M.regular_id

theorem injective_axis_gain : Function.Injective (values axis) :=
  fun _ _ h => coord_injective (congrFun h 0)

variable (D : ModelObj) (k : ℕ) (hD : D.M.StableOverAlgebraics) {Y : Subvariety (D.power line k).X}

include hD in
theorem standard_power_arithmeticSpecials : (D.joint line standard k).V.ArithmeticSpecials :=
  fun _ h => standard_power_special_defined D k hD h

theorem standard_power_boundsDrops_of_special_envelope
    (hy : (D.power_stable line hD stable_line k).envelope Y ∈ (D.joint line standard k).V.data.special) :
    (D.joint line standard k).V.BoundsDrops Y := by
  let hS := D.power_stable line hD stable_line k
  have hx := (standard_power_special_iff_dimension D k (hS.envelope Y)).mp hy
  rw [(standard_power_arithmeticSpecials D k hD).domain_envelope hS] at hx
  exact (standardParameters.power D line k).boundsDrops_of_envelope (D.param_regular line k)
    (external_regular D line k regular_axis_gain) (external_injective D line k injective_axis_gain) hS
    (external_act D line hD stable_line values_axis_act k) hx.ge

theorem standard_power_finite_of_boundsDrops (h : (D.joint line standard k).V.BoundsDrops Y)
    (hd : sdim Y ≤ 1 ∨ (D.joint line standard k).V.data.a Y ≤ 3) :
    (optima (D.joint line standard k).V.data.e (inside (Y : Set (D.power line k).X))).Finite :=
  hd.elim h.finite_curve
    ((standardParameters.power D line k).finite_optima_of_boundsDrops (external_regular D line k regular_axis_gain) h)

theorem standard_power_finite_of_special_envelope
    (hy : (D.power_stable line hD stable_line k).envelope Y ∈ (D.joint line standard k).V.data.special)
    (hd : sdim Y ≤ 1 ∨ (D.joint line standard k).V.data.a Y ≤ 3) :
    (optima (D.joint line standard k).V.data.e (inside (Y : Set (D.power line k).X))).Finite :=
  standard_power_finite_of_boundsDrops D k (standard_power_boundsDrops_of_special_envelope D k hD hy) hd

include hD in
/-- Includes every nonarithmetic surface of orbit dimension at most three in an ordinary power. -/
theorem standard_power_finite_nonarithmetic (hn : ¬ Chow.DefinedOverAlgebraics (D.power line k).M.chow
    (Y : Set (D.power line k).X)) (hd : sdim (whole D.X) + 2 ≤ sdim Y)
    (ha : (D.joint line standard k).V.data.a Y ≤ 3) :
    (optima (D.joint line standard k).V.data.e (inside (Y : Set (D.power line k).X))).Finite := by
  let hS := D.power_stable line hD stable_line k
  have hl : Y < hS.envelope Y := lt_of_le_of_ne (hS.le_envelope Y)
    (fun he => hn (he.symm ▸ hS.envelope_defined Y))
  have ht := sdim_strictMono (D.power line k).smooth.1 hl
  refine standard_power_finite_of_boundsDrops D k ?_ (Or.inr ha)
  apply (standardParameters.power D line k).boundsDrops_of_envelope (D.param_regular line k)
    (external_regular D line k regular_axis_gain) (external_injective D line k injective_axis_gain) hS
    (external_act D line hD stable_line values_axis_act k)
  omega

end
end ZilberPink.Legendre.Factors
