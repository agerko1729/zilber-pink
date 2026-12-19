import ZilberPink.CharacterFamily

/-!
# Local smooth trivializations with bounded displacement derivatives
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Cut Hermitian

variable {B : Type*} [TopologicalSpace B] {q : ℕ} (D : Family B q)

structure Chart (x : B) where
  patch : Set B
  mem : x ∈ patch
  opened : IsOpen patch
  continuous : ∀ y ∈ patch, ContinuousAt (D.branch x) y
  cover : ∀ y ∈ patch, range (D.branch x y) = (D.X y).P
  e : ∀ y ∈ patch, Change (D.X x) (D.X y)
  self : e x mem = Change.refl (D.X x)
  smooth : ∀ y h, ContDiff ℝ 1 ((e y h).map : ℂ → ℂ)
  inverse : ∀ y h, ContDiff ℝ 1 ((e y h).map.symm : ℂ → ℂ)
  small : ∀ y h z, ‖fderiv ℝ (e y h).map z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/16
  values : ∀ y h i, (e y h).map (D.sites x i) = D.branch x y i

theorem Family.exists_chart (x : B) : Nonempty (Chart D x) := by
  obtain ⟨A⟩ := exists_motionBumps (D.marked_injective x)
  obtain ⟨S,hS,_,hb,_⟩ := uniform_motion_differential A.compact_disks (fun _ _ => A.smooth.contDiffAt)
    (Eventually.of_forall fun t _ hz => A.outside t hz) A.at_center
  have ht := (D.local_branch x).and ((D.continuousAt_marked x).tendsto.eventually hS)
  obtain ⟨U,hU,ho,hx⟩ := mem_nhds_iff.mp ht
  have he (y : B) (hy : y ∈ U) := exists_diffeomorphism (A.smooth_plane (D.marked x y)) (hb _ (hU hy).2)
  choose g hg hi using he
  have hc (y) (hy : y ∈ U) (i) : g y hy (D.sites x i) = D.branch x y i := by
    have hm := A.moves (D.marked x y) (some i)
    rw [← hg y hy] at hm
    simpa only [marked,D.center] using hm
  let e := fun y (hy : y ∈ U) => Change.mk (g y hy) (D.maps _ _ _ (hc y hy) (hU hy).1.2)
    (show g y hy (D.X x).w = (D.X y).w.val by rw [hg]; exact A.moves _ none)
  refine ⟨⟨U,hx,ho,fun _ h => (hU h).1.1,fun _ h => (hU h).1.2,e,?_,
    fun y hy => (hg y hy).symm ▸ A.smooth_plane _,hi,?_,hc⟩⟩
  · have hh : g x hx = Homeomorph.refl ℂ := DFunLike.coe_injective ((hg x hx).trans A.at_center)
    simp only [e,Change.refl,hh]
  intro y hy z
  change ‖fderiv ℝ (g y hy) z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/16
  rw [hg]
  exact hb _ (hU hy).2 z

def Family.chart (x : B) : Chart D x := (D.exists_chart x).some

end
end ZilberPink.Energy.Characters
