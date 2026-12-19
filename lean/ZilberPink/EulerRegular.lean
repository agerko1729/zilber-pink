import ZilberPink.EulerPatch
import ZilberPink.EulerResidues
import ZilberPink.EulerAffine

/-!
# Regular coefficients in the normalized coordinates of the base
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open AffineLine Fuchsian

namespace Parameter

variable {P : Finset ℂ} {A B : Parameter (model P)} {a b c d : ℂ}

theorem LinearEnds.avoids (h : A.LinearEnds a b) (x : Space P) :
    coord x ≠ a ∧ coord x ≠ b := by
  constructor
  · intro ha
    apply A.nonzero x
    rw [h.2 x,linearCoord,ha,sub_self,zero_div]
  intro hb
  apply A.ne_one x
  rw [h.2 x,linearCoord,hb,div_self (sub_ne_zero.mpr h.1.symm)]

theorem movingSystem_regular (hA : A.LinearEnds a b) (hB : B.LinearEnds c d)
    (ha : IsAlgebraic ℚ a) (hb : IsAlgebraic ℚ b) (hc : IsAlgebraic ℚ c) (hd : IsAlgebraic ℚ d)
    {s m : ℕ} (E : IntegralEmbedding ((2+2)*(2+2)) s) {x : Space P}
    (L : (model P).ImmersedPlot (whole (Space P)) x m) (i j : Fin s) :
    RegularOverAlgebraics ((model P).chart L.j ∘ L.g) (fun t => movingSystem E a b c d (coord (L.g t)) i j) := by
  let w := (model P).chart L.j ∘ L.g
  have hw : ContinuousAt w 0 := (L.plot.analytic_chart L.chart.self_of_nhds).continuousAt
  have H {q u : ℂ} (hq : IsAlgebraic ℚ q) (hu : IsAlgebraic ℚ u) (hne : coord (L.g 0) ≠ q) :
      RegularOverAlgebraics w (fun t => (coord (L.g t)-q)⁻¹ * u) := by
    have hr : RegularOverAlgebraics w (fun t => coord (L.g t)-q) := by
      simpa only [sub_eq_add_neg,Function.comp_apply] using (regular_coord L).add (regular_constant hq).negative
    exact (hr.inv hw (sub_ne_zero.mpr hne)).mul (regular_constant hu)
  obtain ⟨ua,ub,uc,ud⟩ := algebraic_residues E i j
  obtain ⟨hna,hnb⟩ := hA.avoids (L.g 0)
  obtain ⟨hnc,hnd⟩ := hB.avoids (L.g 0)
  simp_rw [movingSystem_residues]
  exact ((H ha ua hna).add (H hb ub hnb)).add ((H hc uc hnc).add (H hd ud hnd))

end Parameter
end
end ZilberPink.Legendre
