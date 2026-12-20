import ZilberPink.ArithmeticGainProjection
import ZilberPink.ArithmeticGainModular

/-!
# Projecting the arithmetic envelope onto fewer elliptic coordinates

Only equality of source defects on the envelope and its projected
closure is needed. The map may have positive-dimensional fibers.
-/

namespace ZilberPink

open Set Coordinates
noncomputable section

namespace Coordinates.Variation

variable {S D : ModelObj} {r s : ℕ} {W : Variation S.M r} {V : Variation D.M s}
    {π : S.X → D.X} (hπ : S.M.RegularInCharts D.M π)

theorem boundsDrops_of_projection {Y : Subvariety S.X}
    (h : ∀ Z ≤ Y, V.data.e (hπ.imageClosure Z) ≤ W.data.e Z)
    (he : W.data.e Y ≤ V.data.e (hπ.imageClosure Y)) (hb : V.BoundsDrops (hπ.imageClosure Y)) :
    W.BoundsDrops Y := by
  obtain ⟨E,hE,hn,hd⟩ := hb
  let K := (Y : Set S.X) ∩ π ⁻¹' E
  have hk : K ⊂ (Y : Set S.X) := lt_of_le_of_ne inter_subset_left fun hh =>
    hn.not_ge (closure_minimal (image_subset_iff.mpr (fun _ hx => (hh.ge hx).2)) hE)
  refine ⟨K,Y.isClosed.inter (hE.preimage hπ.continuous),hk,fun Z hZ ht x hx => ⟨hZ hx,?_⟩⟩
  exact hd (hπ.imageClosure Z) (closure_mono (image_mono hZ))
    ((h Z hZ).trans_lt (ht.trans_le he)) (subset_closure ⟨x,hx,rfl⟩)

end Coordinates.Variation

namespace Legendre.Factors

open AffineLine
variable (D : ModelObj) {k l : ℕ} (e : Fin l → Fin k)

def selectSlots : (D.power line k).X → (D.power line l).X :=
  (D.power line k).powerMap D line (D.param line k) (D.slot line k ∘ e)

theorem selectSlots_regular : (D.power line k).M.RegularInCharts (D.power line l).M (selectSlots D e) :=
  (D.power line k).regular_powerMap D line (D.param_regular line k) (fun j => D.slot_regular line k (e j))

theorem standard_power_projection_defect (Y : Subvariety (D.power line k).X) :
    (D.joint line standard l).V.data.e ((selectSlots_regular D e).imageClosure Y) ≤
      (D.joint line standard k).V.data.e Y := by
  let S := D.power line k
  have hp (x : S.X) : D.param line l (selectSlots D e x) = D.param line k x :=
    S.param_powerMap D line _ _ x
  have hj (x : S.X) (j : Fin l) : D.slot line l j (selectSlots D e x) = D.slot line k (e j) x :=
    S.slot_powerMap D line _ _ j x
  have hi : Function.Injective (fun x => (selectSlots D e x,values (externalMap D line axis k) x)) := by
    intro x y h
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
    apply external_injective D line k injective_axis_gain
    exact Prod.ext ((hp x).symm.trans ((congrArg (D.param line l) h₁).trans (hp y))) h₂
  exact (standardParameters.power D line k).projection_defect (selectSlots_regular D e)
    (external_regular D line k regular_axis_gain) hi (fun j : Fin l × Fin 1 => (e j.1,j.2))
    (fun x j => (hj x j.1).symm) (standardParameters.power D line l) Y

variable {Y : Subvariety (D.power line k).X}

theorem standard_power_boundsDrops_of_projection
    (he : (D.joint line standard k).V.data.e Y ≤
      (D.joint line standard l).V.data.e ((selectSlots_regular D e).imageClosure Y))
    (ha : (D.joint line standard l).V.data.a ((selectSlots_regular D e).imageClosure Y) ≤ 2) :
    (D.joint line standard k).V.BoundsDrops Y :=
  Variation.boundsDrops_of_projection (selectSlots_regular D e)
    (fun Z _ => standard_power_projection_defect D e Z) he
    (Variation.boundsDrops_of_finite (standard_power_finite_optima D l _ ha))

variable (hD : D.M.StableOverAlgebraics)
local notation "env" => ProjectiveModel.StableOverAlgebraics.envelope (ModelObj.power_stable D line hD stable_line k)

theorem standard_power_boundsDrops_of_projected_envelope
    (he : (D.joint line standard k).V.data.e (env Y) ≤
      (D.joint line standard l).V.data.e ((selectSlots_regular D e).imageClosure (env Y)))
    (ha : (D.joint line standard l).V.data.a ((selectSlots_regular D e).imageClosure (env Y)) ≤ 2) :
    (D.joint line standard k).V.BoundsDrops Y :=
  (standard_power_arithmeticSpecials D k hD).of_envelope (D.power_stable line hD stable_line k)
    (standard_power_boundsDrops_of_projection D e he ha).arithmetic

theorem standard_power_finite_of_projected_envelope
    (he : (D.joint line standard k).V.data.e (env Y) ≤
      (D.joint line standard l).V.data.e ((selectSlots_regular D e).imageClosure (env Y)))
    (ha : (D.joint line standard l).V.data.a ((selectSlots_regular D e).imageClosure (env Y)) ≤ 2)
    (hd : sdim Y ≤ 1 ∨ (D.joint line standard k).V.data.a Y ≤ 3) :
    (optima (D.joint line standard k).V.data.e (inside (Y : Set (D.power line k).X))).Finite :=
  standard_power_finite_of_boundsDrops D k (standard_power_boundsDrops_of_projected_envelope D e hD he ha) hd

end Legendre.Factors
end
end ZilberPink
