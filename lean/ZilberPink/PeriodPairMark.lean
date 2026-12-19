import ZilberPink.PeriodSymmetryGroup
import ZilberPink.CuspTensorMonodromy
import ZilberPink.JointCuspMarking
import ZilberPink.ACAIsometry
import ZilberPink.ReferenceLattice
import ZilberPink.ADGReal

/-!
# Comparing period pencils in one reference lattice
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

open JointCusp PeriodSymmetry HalfplaneProduct
variable (V : Variation M r) (hΓ : V.monodromyGroup z ≤ Γ) (hQ : Γ ≤ isometries (V.Q z))
    {d : ℕ} {f : Vec d → X}

include hΓ hQ in
theorem marked_pencil_at (hf : ∀ t ∈ PuncturedCube.region d, M.AnalyticSource f t) :
    ∃ (H : Vec d × Vec 0 → Mat r) (e : Fin d → RationalChange r),
      (∀ i, e i ∈ Γ) ∧ Pencils V.weight V.label (V.Q z) H (fun i => (e i).l) ∧
      ∀ t ∈ upper d, ∃ γ : Path (M.point (f (down t))) (M.point z), (V.transportedFrame γ).val = H (t,0) := by
  letI := M.pathConnected_points
  let g := fun x : Vec d × Vec 0 => f x.1
  obtain ⟨b,H,e,_,h,hγ⟩ := V.cusp_marking (f := g) (by
    intro u hu _ l q hq h₀
    exact hf _ hu (Prod.fst ∘ q) (analyticAt_fst.comp hq) (congrArg Prod.fst h₀))
  have he (i) : ∃ γ : Path (M.point b) (M.point b), V.transportChange γ = e i := by
    have hm (t : Vec d) : power (fun _ => 1) t = t := funext fun _ => pow_one _
    obtain ⟨γ,hh⟩ := V.monodromy_of_pencil (m := fun _ => 1) (f := g) h (by
      intro u hu
      rw [hm]
      exact hγ _ hu) i
    exact ⟨γ,RationalChange.eq_of_left_eq hh⟩
  let δ := PathConnectedSpace.somePath (M.point b) (M.point z)
  let E := V.transportChange δ
  let G := fun i => E * e i * E⁻¹
  have hG (i) : G i ∈ Γ := by
    obtain ⟨γ,hh⟩ := he i
    exact hΓ ⟨δ.symm.trans (γ.trans δ), by
      simp only [transportChange_trans_mul,transportChange_symm,hh,G,E]⟩
  let K := fun t => E.l * H t
  refine ⟨K,G,hG,⟨?_,?_,fun i => SplitLimit.GradedEnd.real_of_change _,fun i => hQ (hG i)⟩,?_⟩
  · intro u hu
    obtain ⟨hB,hF⟩ := h.marked _ hu
    refine ⟨hB.transport_isometry E (V.transportChange_isometry δ),fun q hq h₀ => ?_⟩
    obtain ⟨F,hF⟩ := hF q hq h₀
    exact ⟨_,hF.of_change E.l E.det_left_ne_zero
      (Eventually.of_forall fun _ _ => (columnSpace_mul ..).symm)⟩
  · intro u hu i
    change E.l * H _ = (G i).l * (E.l * H u)
    rw [h.shift _ hu,← mul_assoc,← mul_assoc,← RationalChange.mul_l,← RationalChange.mul_l,
      show G i * E = E * e i by simp [G,mul_assoc]]
  intro t ht
  obtain ⟨γ,hh⟩ := hγ (t,0) ⟨ht,Metric.mem_ball_self zero_lt_one⟩
  refine ⟨γ.trans δ,?_⟩
  change (V.transportChange (γ.trans δ)).l * _ = E.l * H (t,0)
  rw [transportChange_trans_mul,RationalChange.mul_l,mul_assoc,← hh]
  rfl
end
end ZilberPink.Coordinates.Variation
