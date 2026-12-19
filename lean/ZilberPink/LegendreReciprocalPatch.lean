import ZilberPink.LegendreReciprocalMoving

/-!
# Arithmetic patches in the moving system of the reciprocal curve
-/

namespace ZilberPink.Legendre.Reciprocal

open Set Function Filter Coordinates AffineLine Fuchsian
open scoped Topology
noncomputable section

variable {s m : ℕ} (E : IntegralEmbedding (4*4) s) {x : Line}
    (L : (model poles).ImmersedPlot (whole Line) x m)

theorem regular_pole {q u : ℂ} (hq : q ∈ poles) (hu : IsAlgebraic ℚ u) :
    RegularOverAlgebraics ((model poles).chart L.j ∘ L.g) (fun t => (coord (L.g t)-q)⁻¹ * u) := by
  let w := (model poles).chart L.j ∘ L.g
  have hw : ContinuousAt w 0 := (L.plot.analytic_chart L.chart.self_of_nhds).continuousAt
  have hr : RegularOverAlgebraics w (fun t => coord (L.g t)-q) := by
    simpa only [sub_eq_add_neg,Function.comp_apply] using
      (regular_coord L).add (regular_constant (algebraic_poles q hq)).negative
  have hn : coord (L.g 0) ≠ q := fun he => coord_notMem (L.g 0) (he.symm ▸ hq)
  exact (hr.inv hw (sub_ne_zero.mpr hn)).mul (regular_constant hu)

theorem connection_regular (i j : Fin s) :
    RegularOverAlgebraics ((model poles).chart L.j ∘ L.g) (fun t => connection E (coord (L.g t)) i j) := by
  obtain ⟨ha,hb,hc,hd⟩ := algebraic_residues E i j
  have h₀ := regular_pole L (q := 0) (by simp [poles]) ha
  have h₁ := regular_pole L (q := 1) (by simp [poles]) hb
  have h₂ := regular_pole L (q := 1/2) (by simp [poles]) hc
  have h₃ := regular_pole L (q := 2) (by simp [poles]) hd
  have h₄ := regular_pole L (q := -1) (by simp [poles]) (hc.add hd).neg
  simp_rw [connection_eq,movingSystem_residues]
  exact (((h₀.add h₁).add (h₂.add h₃)).add h₄)

def movingPatch {z : Line} (D : system.MonodromySplit (smooth poles) z) : D.moving.variation.ArithmeticPatch L := by
  let h := movingRealization_flag D
  exact (movingRealization D).arithmeticPatch L h.choose h.choose_spec.1 h.choose_spec.2.1
    h.choose_spec.2.2 (connection_regular D.E L)

end
end ZilberPink.Legendre.Reciprocal
