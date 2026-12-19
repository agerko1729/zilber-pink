import ZilberPink.CharacterReference

/-!
# The moving puncture labels agree with the analytic branches
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Cut Hermitian Motion

variable {B : Type*} [TopologicalSpace B] {q : ℕ} (D : Family B q)

variable [LocPathConnectedSpace B] (b : (D.sheets ℤ).Total)
    (A : PlaneAtlas (D.system b).Total)

namespace Family

variable {U : Set ℂ} (π : B → U)

/-- Each germ of the local labeling is analytic in the parameter coordinate.
Punctures on different sheets of the parameter cover may coincide. -/
structure Branches where
  npos : 0 < q
  F : B → Fin q → ℂ → ℂ
  analytic : ∀ x i, AnalyticAt ℂ (F x i) (π x)
  germ : ∀ x, ∀ᶠ y in 𝓝 x, ∀ i, D.branch x y i = F x i (π y)

variable {π} (H : D.Branches π) (hA : ∀ u, A.proj u = (π u.proj).val)

omit [LocPathConnectedSpace B] in
theorem Branches.center (x) (i) : H.F x i (π x) = D.sites x i := by
  rw [← (H.germ x).self_of_nhds i,D.center]

theorem local_reference (u : (D.system b).Total) :
    ∀ᶠ t in 𝓝 (A.proj u), Nearby (D.reference b A u (A.proj u)) (D.reference b A u t) (D.sites u.proj)
      (fun i => D.branch u.proj ((A.chart u).lift t).proj i) := by
  rw [D.reference_center]
  let C := D.chart u.proj
  let X := (D.X u.proj).cover
  have h := ((D.system b).continuous_proj.continuousAt.tendsto.comp (D.chart_lift b A u))
  filter_upwards [h.eventually (C.opened.eventually_mem C.mem)] with t ht
  by_cases he : t = A.proj u
  · subst t
    rw [D.reference_center,(A.chart u).recover (A.mem u),D.center]
    let φ := moveMarking X (Homeomorph.refl ℂ) contDiff_id contDiff_id
    refine ⟨φ.trans φ.symm,Homeomorph.refl ℂ,fun _ _ => rfl,differentiable_id,fun _ => rfl,fun z => ?_⟩
    change ‖fderiv ℝ id z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/16
    rw [fderiv_id,sub_self,norm_zero]
    norm_num
  change ((A.chart u).lift t).proj ∈ (D.chart u.proj).patch at ht
  simp only [reference,if_neg he,homeo,dif_pos ht]
  exact nearby_move _ _ (C.smooth _ ht) (C.inverse _ ht) (C.values _ ht) (C.small _ ht)

include hA in
theorem nearby_reference (u : (D.system b).Total) :
    ∀ᶠ t in 𝓝 (A.proj u), Nearby (D.reference b A u (A.proj u)) (D.reference b A u t) (D.sites u.proj)
      (fun i => H.F u.proj i t) := by
  have h := (D.system b).continuous_proj.continuousAt.tendsto.comp (D.chart_lift b A u)
  filter_upwards [D.local_reference b A u,h.eventually (H.germ _),
    (A.chart u).open_domain.eventually_mem ((A.chart u).project (A.mem u))] with t hh hj ht
  have he : D.branch u.proj ((A.chart u).lift t).proj = fun i => H.F u.proj i t := by
    funext i
    exact (hj i).trans (congrArg _ ((hA _).symm.trans ((A.chart u).proj t ht)))
  rwa [he] at hh

end Family

end
end ZilberPink.Energy.Characters
