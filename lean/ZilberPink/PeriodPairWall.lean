import ZilberPink.PeriodPairTurn
import ZilberPink.LiftWallPencil
import ZilberPink.DivisorGeometryLimit

/-!
# An entire wall of period limits from one radial return
-/

namespace ZilberPink.Coordinates.Variation

open Function Set Filter
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T]
  {n m r : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
  {Γ : Subgroup (RationalChange r)}

variable [IrreducibleSpace X] {V : Variation M r} {x z : X}

open DomainQuotient
variable (V : Variation M r) (hs : M.Smooth) (hΓ : V.monodromyGroup z ≤ Γ)
  (hl : V.DomainLevel hs z Γ)
  {b : DomainQuotient Γ (V.hodgeDomain z)} {d k : ℕ}

include hl

open JointCusp PeriodSymmetry HalfplaneProduct JointCusp.Wall
variable (hQ : Γ ≤ isometries (V.Q z)) (hI : ∀ E ∈ Γ, E.integral)
    {f : Vec d → X} {g : Vec (d+1) → X}

include hQ hI

theorem exists_period_wall (hg : ∀ t ∈ PuncturedCube.region (d+1), M.AnalyticSource g t)
    {q : Vec d} (hq : q ∈ upper d) (hb : Tendsto (V.hodgePeriodMap hΓ hs ∘ M.point ∘ g ∘ wallRay 1 q)
      atTop (𝓝 b)) :
    ∃ (m : ℕ) (K : Vec d × Vec 0 → Mat r) (e : Fin d → RationalChange r),
      0 < m ∧ (∀ i, e i ∈ Γ) ∧ Pencils V.weight V.label (V.Q z) K (fun i => (e i).l) ∧
      ∀ t ∈ upper d, ∃ C : V.hodgeDomain z, C.val.val = K (t,0) ∧
        Tendsto (V.hodgePeriodMap hΓ hs ∘ M.point ∘ g ∘ wallRay m t) atTop (𝓝 (project C)) := by
  obtain ⟨H,e,he,h,hγ⟩ := V.marked_pencil_at hΓ hQ hg
  have ho := V.order_of_wallRay hΓ hQ hI h (he 0) hγ hq ((continuous_subtype_val.tendsto b).comp hb)
  let m := orderOf (e 0)
  have hm : 0 < m := ho.orderOf_pos
  let N := headPower d m
  have hN : ∀ i, 0 < N i := Fin.cases hm (fun _ => Nat.zero_lt_one)
  obtain ⟨K,hK,ht⟩ := (h.powered hN).exists_wall (by
    change (e 0 ^ orderOf (e 0)).l = 1
    rw [pow_orderOf_eq_one,RationalChange.one_l])
  refine ⟨m,K,fun i => e i.succ ^ N i.succ,hm,fun i => Γ.pow_mem (he _) _,hK,fun t hu => ?_⟩
  apply V.period_limit_of_parts hs hΓ hl (hK.marked (t,0) ⟨hu,Metric.mem_ball_self zero_lt_one⟩).1 (ht t hu)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have h' := hγ _ (scale_mem hN (cons_upper hu (by simpa using hy : 0 < ((y:ℂ)*Complex.I).im)).1)
  rw [down_wall] at h'
  exact h'
end
end ZilberPink.Coordinates.Variation
