import ZilberPink.LowFamilyNearOrbit
import ZilberPink.LowFamilyGeneric
import ZilberPink.HodgeCurveApproach

/-!
# Geometric finite orbit from frequently nonexceptional marked realizations
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates PathCover Fuchsian Fuchsian.Infinitesimal

namespace Family

variable {B : Type} [TopologicalSpace B] {q r : ℕ} (D : Family B q) {x y : B}

open BoundaryFamily Equations.Filtered AffineLine
variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {b c d : (D.sheets (Mat r)).Total} {S : Set (Path (D.X b.proj).w (D.X b.proj).w)}

variable {L : Mat r}

open Configuration Equations.Filtered.Exceptional
variable {k n l : ℕ}

variable {T : ModelObj} (F : Family T.M.Points q) {j : Fin T.n} {s : Fin q → Fin T.n}

open Equations
variable {z : T.M.Points} (V : Variation (model (F.X z).P) r)
    {R : Set (Path (F.X z).w (F.X z).w)} {u : Vec T.n} {O : Set (Vec T.n)}

/-- Nearby specializations actually belong to the base by
stability. No arithmetic genericity of the center is assumed. -/
theorem finite_hodge_frequently (ht : T.M.StableOverAlgebraics) (hj : ∀ x, T.M.rep x j ≠ 0)
    (hp : ∀ x, deleted s (T.M.chart j x) = (F.X (T.M.point x)).P)
    (hm : F.stationary) (hx : F.arithmeticMark) (hs : R.Finite) (hg : Generates R)
    (hu : T.M.chart j (T.M.value z) = u)
    (he : ∃ᶠ y in 𝓝 u, y ∈ markedLocus V (F.X z).w R s u O ∧
      y ∉ lowTuples T.n (Order.height (whole T.X)).toNat) : F.FiniteHodgeOrbit z V := by
  letI := T.smooth.2.locPathConnected_points
  apply F.finite_hodge_near V hm hs hg
  intro hn
  obtain ⟨W,hW,h⟩ := ((T.M.eventually_point_iff (T.M.value z) _).mp hn).in_chart (hj _)
  have hl := ht.eventually_chart_of_specializes T.M.definedOverAlgebraics_univ (mem_univ (T.M.value z)) (hj _)
  rw [hu] at hW hl
  obtain ⟨y,⟨ha,hb⟩,hw,hy⟩ := (he.and_eventually (inter_mem hW hl)).exists
  obtain ⟨t,_,ht',rfl⟩ := hy (mem_parameterClosure.mp ha.2.1)
  apply h t ht' hw
  exact ⟨(hp t) ▸ ha.2.2,fun U => F.finite_hodge_on_model ht hj hp hm hx hb U⟩

theorem finite_hodge_on_curve (ht : T.M.StableOverAlgebraics) (hj : ∀ x, T.M.rep x j ≠ 0)
    (hp : ∀ x, deleted s (T.M.chart j x) = (F.X (T.M.point x)).P)
    (hm : F.stationary) (hx : F.arithmeticMark) (hs : R.Finite) (hg : Generates R)
    (hu : T.M.chart j (T.M.value z) = u) (hd : (Order.height (whole T.X)).toNat ≤ 1)
    (he : UncountableGerm (markedLocus V (F.X z).w R s u O) u) : F.FiniteHodgeOrbit z V :=
  F.finite_hodge_frequently V ht hj hp hm hx hs hg hu (he.avoids ((small_lowTuples _).countable hd))

end Family
end
end ZilberPink.Energy.Characters
