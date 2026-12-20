import ZilberPink.TangentMotionSection
import ZilberPink.ProjectionMotionOmission

/-!
# First-order isomonodromy at the center detects arithmetic trace preservation
-/

namespace ZilberPink.Fuchsian

open Function Set Filter
open Coordinates
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Infinitesimal

open PlaneVariation LogDegree
variable {r : ℕ} {A B C F U : ℂ → Mat r} {e : ℕ} {p : ℂ}

namespace Equations

open Matrix
variable {K : Type} [CommRing K] (φ : K →+* ℂ) {d : Fin r → ℤ} {m : ℤ}

variable {l : ℕ}

open PathCover PlaneFlag
variable {P : Finset ℂ}

open FrameTuple FreeCoordinates
variable {h n q : ℕ} {p : Vec (h+r*r)} {C : Specialization.Chart p n}
    {w : Vec h → Space d l} {v : Vec h → Fin l → ℂ} {x : punctured P}

namespace Filtered

open ArithmeticKernel
local notation "k₀" => algebraicClosure ℚ ℂ
variable {a : Fin r → ℤ} {u : ℤ} {e : ℕ}

open BoundaryFamily RealizedFamily
variable {W : Slots d l → Ring h} {Q B : FamilyMatrix h r} {N : Mat r}
    {V : Variation (AffineLine.model P) r} {S : Set (Path x x)} {t : Vec n}

variable [Fintype S] (H : HodgeChart C W Q B v e V x N S)

open ConstantRank GaugeFamily
variable {k : ℕ} (D : Specialization.Chart (source C 0) k)

open ScottMotion Exceptional

include H in
theorem HodgeChart.liftable_of_alignment (s : Fin l → Fin h) (hv : v = fun y => y ∘ s)
    (hx : IsAlgebraic ℚ x.val) (hm : MotionAligns V x) : Liftable H.loops (source C) := by
  obtain ⟨k,⟨D⟩⟩ := Specialization.exists_chart (source C 0)
  have hc : source C 0 = base h r p ∘ id ∘ id := congrArg (base h r) C.center
  have hf := regular_base h r C.g
  have hr : k ≤ H.rank id := H.rank_of_aligns s hv id id (hc ▸ D) hf hx hm
  obtain ⟨J,hJ,h₀,hh⟩ := H.full_projection (f:=id) D hf hr
  exact ⟨J,hJ,h₀,hh.mono fun y hy hs =>
    ⟨congrArg Prod.fst ((H.level.eq_iff _).mpr (hy hs).1),(hy hs).2.2⟩⟩

include H in
theorem HodgeChart.integral_of_liftable (s : Fin l → Fin h) (hv : v = fun y => y ∘ s)
    (hx : IsAlgebraic ℚ x.val) (hl : Liftable H.loops (source C)) : RealizesNearby W s x.val (unmark N p) := by
  subst v
  obtain ⟨J,hJ,h₀,he⟩ := hl
  have hjt := hJ.continuousAt.tendsto
  rw [h₀] at hjt
  obtain ⟨L,hL,hc⟩ := (H.correct hx).self_of_nhds H.level
  have ht : Tendsto (unmark N ∘ C.g) (𝓝 0) (𝓝 (unmark N p)) := by
    have hh := C.analytic.continuousAt.tendsto
    rw [C.center] at hh
    exact (changeMark_analytic N⁻¹ p).continuousAt.tendsto.comp hh
  intro U hU
  rw [base_unmark,← show source C 0 = base h r p from congrArg (base h r) C.center]
  filter_upwards [he,hjt.eventually hc,(hL.comp hjt).eventually H.integral_level,((ht.comp hL).comp hjt).eventually hU]
    with y he hc hi hu hs
  obtain ⟨ha,hb⟩ := he (mem_parameterClosure.mpr hs)
  obtain ⟨hc,hd⟩ := hc ha
  refine ⟨unmark N (C.g (L (J y))),hu,?_,?_⟩
  · rw [base_unmark];exact hd.trans hb
  exact (H.returnsIntegral_iff (remark_unmark _ H.mark).symm).mp (hi hc)

include H in
theorem HodgeChart.omissions_iff_velocities (s : Fin l → Fin h) (hv : v = fun y => y ∘ s)
    (hx : IsAlgebraic ℚ x.val) : OmitsDisks V x ↔ LiftsVelocities C W x.val D := by
  constructor
  · exact fun ha => H.velocities_of_liftable D (H.liftable_of_alignment s hv hx (ha.aligns hx))
  intro hD
  exact H.omissions_of_integral s hv hx (H.integral_of_liftable s hv hx (H.liftable_of_velocities D hx hD))

end Filtered

end Equations

end Infinitesimal
end
end ZilberPink.Fuchsian
