import ZilberPink.SpinInnerRay
import ZilberPink.SpinInnerRatio
import ZilberPink.SpinSquareLocal

/-!
# The highest column of an adapted inverse frame moves projectively on every punctured germ
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
variable {r : ℕ} {I : Type*}

open Matrix AffineLine PlaneVariation
open scoped Matrix.Norms.Frobenius

def highColumn (j : Fin 3) (F : ℂ → Mat 3) (t : ℂ) : Vec 3 := (F t)⁻¹.col j

variable {P : Finset ℂ} {V : Variation (model P) 3} {A : ℂ → Mat 3}
    (C : Realization V A) (i : Space P) (j : Fin 3)

theorem analytic_highColumn : AnalyticAt ℂ (highColumn j (C.C i)) (coord i) := by
  have ha := Infinitesimal.analytic_inv_family (FlatForm.analytic_frame C i) (C.det i)
  exact analyticAt_pi_iff.mpr fun k => LogDegree.analytic_entry ha k j

theorem highColumn_ne : highColumn j (C.C i) (coord i) ≠ 0 := by
  intro h
  have hn : (C.C i (coord i))⁻¹.det ≠ 0 := by
    rw [det_nonsing_inv,Ring.inverse_eq_inv]
    exact inv_ne_zero (C.det i)
  exact hn (det_eq_zero_of_column_eq_zero j fun k => congrFun h k)

theorem column_in_top (h : FlatForm.Adapted C (fun _ => 1)) (hs : Shape V.label) (hj : V.label j = 1) :
    ∀ᶠ t in 𝓝 (coord i), line P t ∈ V.patch i ∧ highColumn j (C.C i) t ∈ piece V.label (V.H i (line P t)) 1 := by
  filter_upwards [h.flat_steps i] with t ht
  have hh : highColumn j (C.C i) t ∈ step V.label (V.H i (line P t)) (V.label j) := by
    rw [←ht.2,FlatForm.flat,mul_one]
    exact column_mem_step _ _ j
  rw [hj] at hh
  obtain ⟨u,hu,he⟩ := hh
  exact ⟨ht.1,u,fun k hk => hu k (fun h' => hk (le_antisymm (hs.hi k) h')),he⟩

theorem moving_column (h : FlatForm.Adapted C (fun _ => 1)) (hw : V.weight = 0)
    (hs : Shape V.label) (hj : V.label j = 1) (hp : 0 < V.data.p (whole (Space P))) :
    ∀ᶠ t in 𝓝[≠] (coord i), ∀ c : ℂ, deriv (highColumn j (C.C i)) t ≠ c • highColumn j (C.C i) t := by
  refine moving_ray (analytic_highColumn C i j) (highColumn_ne C i j) (fun hn => ?_)
  apply no_fixed_ray (i:=i) hw hs hp (highColumn_ne C i j)
  have he := near_coord ((column_in_top C i j h hs hj).and hn)
  refine he.mono fun u hu => ?_
  obtain ⟨⟨_,hh⟩,c,hc⟩ := hu
  rw [line_coord] at hh
  rw [hc]
  exact FiniteMonodromy.columns_smul hh c

end
end ZilberPink.Fuchsian.SpinSquare
