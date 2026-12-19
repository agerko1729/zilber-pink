import ZilberPink.YDArclength
import ZilberPink.YDLift

/-!
# Lifting a chain on any subarc

All estimates use the cost of the original path.
No injectivity of the path or disjointness of its
successive disks is required.
-/

namespace ZilberPink.Energy.PathDisks

open Set Metric

variable {s t : ℝ} (A : PathDisks s t) {Ω : Type*} [TopologicalSpace Ω] {U : Set ℂ}

structure Lifted (π : Ω → U) (γ : ℝ → Ω) (u v : ℝ) where
  last : ℕ
  time : ℕ → ℝ
  chart : ∀ i, DiskLift π (A.D (time i))
  count : (last : ℝ) + 1 ≤ 3 * A.cost t + 2
  start : time 0 = u
  finish : time last = v
  mem : ∀ i, time i ∈ Icc u v
  center : ∀ i, (chart i).lift (A.D (time i)).center = γ (time i)
  next : ∀ i < last, (A.D (time i)).Next (A.D (time (i+1)))
  overlap : ∀ i < last, EqOn (chart i).lift (chart (i+1)).lift
    ((A.D (time i)).region ∩ (A.D (time (i+1))).region)

theorem exists_lifted {π : Ω → U} (hc : IsCoveringMap π) {γ : ℝ → Ω}
    {u v : ℝ} (hs : s ≤ u) (hu : u ≤ v) (ht : v ≤ t) (hγ : ContinuousOn γ (Icc u v))
    (hπ : ∀ x ∈ Icc u v, (π (γ x)).val = (A.D x).center)
    (hm : ∀ x ∈ Icc u v, (A.D x).region ⊆ U) : Nonempty (A.Lifted π γ u v) := by
  obtain ⟨n,w,hn,h₀,h₁,hw,h⟩ := A.exists_mesh hs hu ht
  choose L hL using fun i => exists_diskLift hc (hm (w i) (hw i)) (hπ (w i) (hw i))
  refine ⟨⟨n,w,L,hn,h₀,h₁,hw,hL,fun i hi => (h i hi).2.1,fun i hi => ?_⟩⟩
  obtain ⟨hw',_,hmem⟩ := h i hi
  have hsub : Icc (w i) (w (i+1)) ⊆ Icc u v := Icc_subset_Icc (hw i).1 (hw (i+1)).2
  have he : (L i).lift (π (γ (w i))).val = γ (w i) := by rw [hπ _ (hw i),hL]
  have hc' := (L i).along hc hw' (hγ.mono hsub)
    (fun x hx => by rw [hπ _ (hsub hx)]; exact hmem x hx) he
  have hh := hc' (w (i+1)) (right_mem_Icc.mpr hw')
  rw [hπ _ (hw (i+1))] at hh
  exact (L i).agree (L (i+1)) hc ⟨hmem _ (right_mem_Icc.mpr hw'),mem_closedBall_self (A.D _).pos.le⟩
    (hh.trans (hL _).symm)

end ZilberPink.Energy.PathDisks
