import ZilberPink.AAICharts
import ZilberPink.AAIProduct

/-!
# The integral markings on a direct image
-/

namespace ZilberPink.Coordinates.DirectImage.Charts

open Set Function Filter
open scoped Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {m n q r : ℕ}
    {M : ProjectiveModel X m} {N : ProjectiveModel Y n} {f : X → Y}
    {h : M.RegularInCharts N f}

variable (C : Charts h q) (V : Variation M r)

def center (i : Y) (a : Fin q) := C.branch i a i

def patch (i : Y) : Set Y :=
  {y | N.point y ∈ (C.charts (N.point i)).U ∧ ∀ a, C.branch i a y ∈ V.patch (C.center i a)}

theorem covers (i : Y) : i ∈ C.patch V i :=
  ⟨(C.charts _).mem, fun _ => V.covers _⟩

theorem openPatch (i y : Y) (hy : y ∈ C.patch V i) : N.Near y (fun z => z ∈ C.patch V i) := by
  have ha (a : Fin q) : ∀ᶠ z in 𝓝 (N.point y), C.branch i a (N.value z) ∈ V.patch (C.center i a) :=
    (C.continuousAt_sheet hy.1 a).eventually
      ((M.eventually_point_iff _ (fun u => M.value u ∈ V.patch (C.center i a))).mpr
        (V.openPatch _ _ (hy.2 a)))
  apply (N.eventually_point_iff y (fun z => N.value z ∈ C.patch V i)).mp
  filter_upwards [(C.charts _).isOpen.mem_nhds hy.1, eventually_all.mpr ha] with z hz hz'
  exact ⟨hz,hz'⟩

def entry (i j y : Y) (a : Fin q) :=
  V.change (C.center i a) (C.center j (C.perm i j y a)) (C.branch i a y)

def change (i j y : Y) := blocks (C.perm i j y) (C.entry V i j y)

theorem shifted_mem {j y : Y} (hj : y ∈ C.patch V j) (i : Y) (a : Fin q) :
    C.branch i a y ∈ V.patch (C.center j (C.perm i j y a)) := by
  simpa only [shift] using hj.2 (C.perm i j y a)

theorem id_change (i y : Y) (hi : y ∈ C.patch V i) : C.change V i i y = 1 := by
  have he : C.entry V i i y = fun _ => 1 := by
    funext a
    simp only [entry, perm_id, Equiv.refl_apply, V.id_change _ _ (hi.2 a)]
  rw [change, he, perm_id]
  exact diag_one

theorem cocycle (i j k y : Y) (hi : y ∈ C.patch V i) (hj : y ∈ C.patch V j)
    (hk : y ∈ C.patch V k) : C.change V i j y * C.change V j k y = C.change V i k y := by
  unfold change
  rw [blocks_mul, perm_trans]
  apply congrArg (blocks _)
  funext a
  have he : C.perm j k y (C.perm i j y a) = C.perm i k y a :=
    congrArg (fun e : Equiv.Perm (Fin q) => e a) (C.perm_trans i j k y)
  simp only [entry, he, shift]
  exact V.cocycle _ _ _ _ (hi.2 a) (C.shifted_mem V hj i a) (C.shifted_mem V hk i a)

theorem locallyConstant (i j y : Y) (hi : y ∈ C.patch V i) (hj : y ∈ C.patch V j) :
    N.Near y (fun z => C.change V i j z = C.change V i j y) := by
  have ha (a : Fin q) := V.locallyConstant _ _ _ (hi.2 a) (C.shifted_mem V hj i a)
  let A := fun a x => V.change (C.center i a) (C.center j (C.perm i j y a)) x
  have hb (a : Fin q) : ∀ᶠ z in 𝓝 (N.point y),
      A a (C.branch i a (N.value z)) = C.entry V i j y a :=
    (C.continuousAt_sheet hi.1 a).eventually
      ((M.eventually_point_iff _ (fun u => A a (M.value u) = C.entry V i j y a)).mpr (ha a))
  apply (N.eventually_point_iff y (fun z => C.change V i j (N.value z) = C.change V i j y)).mp
  filter_upwards [C.perm_near hi.1 hj.1, eventually_all.mpr hb] with z hz hA
  unfold change
  rw [hz]
  apply congrArg (blocks _)
  funext a
  unfold entry
  rw [hz]
  exact hA a

end ZilberPink.Coordinates.DirectImage.Charts
