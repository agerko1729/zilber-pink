import ZilberPink.YUShears

/-!
# Parameter flags on a shear orbit

Start with a filtered diagram at a single point and
move the upper flag by unipotent translations. Every
integral translation gives a parameter symmetry.
-/

namespace ZilberPink.PairedFlags

open Set Coordinates MatrixWords Filter
open scoped Topology

variable {m q : ℕ} {π : Vec m →ₗ[ℂ] Vec q} (F : ShearFamily π)

namespace ShearFamily

noncomputable def frame (C : Mat m) (v : Vec F.d) : Mat m := F.period v * C

@[simp] theorem frame_zero (C : Mat m) : F.frame C 0 = C := by simp [frame]

theorem frame_det {C : Mat m} (hC : C.det ≠ 0) (v : Vec F.d) : (F.frame C v).det ≠ 0 := by
  rw [frame,Matrix.det_mul]
  exact mul_ne_zero (F.period_det v) hC

theorem frame_analyticAt (C : Mat m) (v : Vec F.d) (i j : Fin m) :
    AnalyticAt ℂ (fun t => F.frame C t i j) v := by
  change AnalyticAt ℂ (fun t => ∑ k, F.period t i k * C k j) v
  exact Finset.analyticAt_fun_sum _ fun k _ => (F.analyticAt i k v).fun_mul analyticAt_const

theorem frame_add (C : Mat m) (v t : Vec F.d) :
    F.frame C (v+t) = F.period v * F.frame C t := by
  rw [frame,frame,period_add,mul_assoc]

theorem flagAnalyticAt {C : Mat m} (hc : C.det ≠ 0) (a : Fin m → ℤ) (v : Vec F.d) :
    FlagAnalyticAt a (F.frame C) v := by
  let e := Homeomorph.addLeft v
  have he : e 0 = v := add_zero v
  have ho := e.map_nhds_eq 0
  rw [he] at ho
  refine ⟨F.d,e,F.frame C ∘ e,he,ho.ge,Eventually.of_forall fun _ => e.continuous.continuousAt,?_,?_⟩
  · intro i j
    exact (F.frame_analyticAt C v i j).comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero v)
  exact Eventually.of_forall fun t => ⟨F.frame_det hc _,fun _ => rfl⟩

noncomputable def parameter (a : Fin m → ℤ) (C : Mat m) (hC : C.det ≠ 0) : ParameterFlags m where
  Ω := Vec F.d
  label := a
  frame := F.frame C
  analytic := F.flagAnalyticAt hC a
  loops := F.period '' integerGrid F.d
  invertible := by rintro _ ⟨v,_,rfl⟩; exact F.period_det v
  equivariant := by
    rintro _ ⟨v,_,rfl⟩ x
    refine ⟨x-v,fun p => ?_⟩
    rw [show (F.period v).mulVec '' step a (F.frame C (x-v)) p =
      step a (F.period v * F.frame C (x-v)) p from (columnSpace_mul ..).symm]
    rw [← F.frame_add,add_sub_cancel]

theorem parameter_shears (a : Fin m → ℤ) (C : Mat m) (hC : C.det ≠ 0) :
    HasShears π (F.parameter a C hC).loops :=
  F.hasShears fun t ht => subset_affine _ ⟨t,ht,rfl⟩

end ShearFamily

noncomputable def Diagram.orbitBlock {k l s : ℕ} {U : Submodule ℂ (Vec s)} {b : Vec s}
    (G : Diagram ℂ (Vec m) (Vec q) (Vec k) (Vec l) (Vec s) (Vec s))
    (F : ShearFamily G.π) (a : Fin m → ℤ) (C : Mat m) (hC : C.det ≠ 0) (p : ℤ)
    (hJ : ¬ G.π.ker ≤ stepSpace a C p) (hL : ∀ v ∈ U, G.Lifts (stepSpace a C p) v b) :
    SuspensionBlock s U b where
  m := m
  q := q
  k := k
  l := l
  diagram := G
  parameter := F.parameter a C hC
  shears := F.parameter_shears a C hC
  center := (0 : Vec F.d)
  p := p
  missing := by
    change ¬ G.π.ker ≤ stepSpace a (F.frame C 0) p
    rwa [F.frame_zero]
  lifts := by
    change ∀ v ∈ U, G.Lifts (stepSpace a (F.frame C 0) p) v b
    rwa [F.frame_zero]

end ZilberPink.PairedFlags
