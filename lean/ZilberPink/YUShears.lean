import ZilberPink.YUGrid
import ZilberPink.YRParameter

/-!
# Complex unipotent orbits of flags

Parametrize the linear maps into the kernel of a
quotient. Integral translations in these coordinates
suffice to realize all shear tests.
-/

namespace ZilberPink.PairedFlags

open Set Coordinates MatrixWords Filter
open scoped Topology

variable {m q : ℕ} (π : Vec m →ₗ[ℂ] Vec q)

structure ShearFamily where
  d : ℕ
  linear : Vec d →ₗ[ℂ] (Vec q →ₗ[ℂ] Vec m)
  maps : ∀ t, (linear t).range ≤ π.ker
  onto : ∀ u : Vec q →ₗ[ℂ] Vec m, u.range ≤ π.ker → ∃ t, linear t = u

theorem exists_shearFamily : Nonempty (ShearFamily π) := by
  let U := Vec q →ₗ[ℂ] π.ker
  let f := (Module.finBasis ℂ U).equivFun.symm
  refine ⟨⟨Module.finrank ℂ U, ?_, ?_, ?_⟩⟩
  · exact { toFun := fun t => π.ker.subtype.comp (f t)
            map_add' := fun _ _ => by rw [map_add,LinearMap.comp_add]
            map_smul' := fun _ _ => by rw [map_smul,LinearMap.comp_smul]; rfl }
  · rintro t _ ⟨v,rfl⟩
    exact (f t v).property
  intro u hu
  let g := u.codRestrict π.ker fun x => hu ⟨x,rfl⟩
  obtain ⟨t,ht⟩ := f.surjective g
  refine ⟨t,?_⟩
  change π.ker.subtype.comp (f t) = _
  rw [ht]
  rfl

namespace ShearFamily

variable {π} (F : ShearFamily π)

noncomputable def nil : Vec F.d →ₗ[ℂ] Mat m where
  toFun t := LinearMap.toMatrix' ((F.linear t).comp π)
  map_add' _ _ := by rw [map_add,LinearMap.add_comp,map_add]
  map_smul' _ _ := by rw [map_smul,LinearMap.smul_comp,map_smul]; rfl

noncomputable def period (t : Vec F.d) : Mat m := 1 + F.nil t

@[simp] theorem period_zero : F.period 0 = 1 := by simp [period]

theorem period_eq (t : Vec F.d) : F.period t = LinearMap.toMatrix' (shear π (F.linear t)) := by
  let e : Module.End ℂ (Vec m) ≃ₐ[ℂ] Mat m := Matrix.toLinAlgEquiv'.symm
  change 1 + e _ = e (1 + (F.linear t).comp π)
  rw [map_add,map_one]

theorem period_mulVec (t : Vec F.d) (v : Vec m) : (F.period t).mulVec v = v + F.linear t (π v) := by
  rw [period_eq,LinearMap.toMatrix'_mulVec,shear_apply]

theorem period_add (t u : Vec F.d) : F.period (t+u) = F.period t * F.period u := by
  refine Matrix.ext_iff_mulVec.mpr fun v => ?_
  have he : π (F.linear u (π v)) = 0 := F.maps u ⟨π v,rfl⟩
  rw [← Matrix.mulVec_mulVec,period_mulVec,period_mulVec,period_mulVec,map_add,map_add,he,add_zero,
    LinearMap.add_apply]
  abel

theorem period_det (t : Vec F.d) : (F.period t).det ≠ 0 := by
  apply Matrix.det_ne_zero_of_right_inverse (B := F.period (-t))
  rw [← period_add,add_neg_cancel,period_zero]

theorem hasShears {S : Set (Mat m)} (h : ∀ v ∈ integerGrid F.d, F.period v ∈ affine S) : HasShears π S := by
  intro u hu
  obtain ⟨t,rfl⟩ := F.onto u hu
  rw [← F.period_eq]
  exact ⟨F.period_det t,affine_linear_of_integerGrid F.nil 1 h t⟩

theorem analyticAt (i j : Fin m) (t : Vec F.d) : AnalyticAt ℂ (fun x => F.period x i j) t := by
  let L : Vec F.d →ₗ[ℂ] ℂ := {
    toFun := fun x => F.nil x i j
    map_add' := fun _ _ => by rw [map_add]; rfl
    map_smul' := fun _ _ => by rw [map_smul]; rfl }
  exact analyticAt_const.add (L.toContinuousLinearMap.analyticAt t)

end ShearFamily
end ZilberPink.PairedFlags
