import ZilberPink.AAISheets
import ZilberPink.GOTransport

/-!
# Local changes of sheet ordering
-/

namespace ZilberPink.Coordinates.DirectImage

open Set Function Filter
open scoped Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {m n q r : ℕ}
    {M : ProjectiveModel X m} {N : ProjectiveModel Y n} {f : X → Y}
    {h : M.RegularInCharts N f}

structure Charts (h : M.RegularInCharts N f) (q : ℕ) where
  cover : IsCoveringMap h.onPoints
  charts : ∀ y, SheetsAt h.onPoints q y
  lift_plot : ∀ {d : ℕ} {g : Vec d → X},
    ContinuousAt (M.point ∘ g) 0 → N.Plot (f ∘ g) → M.Plot g

namespace Charts

variable (C : Charts h q)

def sheet (i : Y) (a : Fin q) (z : N.Points) : M.Points :=
  ((C.charts (N.point i)).order z a).val

def branch (i : Y) (a : Fin q) (y : Y) := M.value (C.sheet i a (N.point y))

def perm (i j y : Y) := ((C.charts (N.point i)).order (N.point y)).trans
  ((C.charts (N.point j)).order (N.point y)).symm

@[simp] theorem proj (i : Y) (a : Fin q) (y : Y) : f (C.branch i a y) = y :=
  ((C.charts (N.point i)).order (N.point y) a).property

theorem injective (i y : Y) : Injective (fun a => C.branch i a y) :=
  fun _ _ he => ((C.charts (N.point i)).order (N.point y)).injective (Subtype.ext he)

@[simp] theorem shift (i j y : Y) (a : Fin q) :
    C.branch j (C.perm i j y a) y = C.branch i a y := by
  simp only [branch, sheet, perm, Equiv.trans_apply, Equiv.apply_symm_apply]

@[simp] theorem perm_id (i y : Y) : C.perm i i y = Equiv.refl _ :=
  Equiv.ext fun _ => Equiv.symm_apply_apply _ _

theorem perm_trans (i j k y : Y) :
    (C.perm i j y).trans (C.perm j k y) = C.perm i k y := by
  apply Equiv.ext
  intro a
  simp only [perm, Equiv.trans_apply, Equiv.apply_symm_apply]

theorem continuousAt_sheet {i y : Y} (hy : N.point y ∈ (C.charts (N.point i)).U)
    (a : Fin q) : ContinuousAt (C.sheet i a) (N.point y) :=
  ((C.charts _).cont a _ hy).continuousAt ((C.charts _).isOpen.mem_nhds hy)

include C in
theorem same_lift {Z : Type} [TopologicalSpace Z] {t : Z} {u v : Z → M.Points}
    (hu : ContinuousAt u t) (hv : ContinuousAt v t) (he : u t = v t)
    (hg : ∀ z, h.onPoints (u z) = h.onPoints (v z)) :
    ∀ᶠ z in 𝓝 t, u z = v z := by
  obtain ⟨U,hU,hi⟩ := isLocallyInjective_iff_nhds.mp C.cover.isLocalHomeomorph.isLocallyInjective (u t)
  filter_upwards [hu hU, hv (he ▸ hU)] with z hz hz'
  exact hi hz hz' (hg z)

theorem perm_near {i j y : Y} (hi : N.point y ∈ (C.charts (N.point i)).U)
    (hj : N.point y ∈ (C.charts (N.point j)).U) :
    ∀ᶠ z in 𝓝 (N.point y), C.perm i j (N.value z) = C.perm i j y := by
  have ha (a : Fin q) := C.same_lift (C.continuousAt_sheet hj (C.perm i j y a))
    (C.continuousAt_sheet hi a) (congrArg M.point (C.shift i j y a))
    (fun z => congrArg N.point ((C.proj j (C.perm i j y a) (N.value z)).trans
      (C.proj i a (N.value z)).symm))
  filter_upwards [eventually_all.mpr ha] with z hz
  apply Equiv.ext
  intro a
  exact C.injective j _ ((C.shift i j _ a).trans (congrArg M.value (hz a)).symm)

end Charts
end ZilberPink.Coordinates.DirectImage
