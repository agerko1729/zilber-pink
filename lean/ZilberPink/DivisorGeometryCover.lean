import ZilberPink.DivisorGeometryDeck
import ZilberPink.DivisorGeometryLog
import ZilberPink.ExtensionGeometryMass
import ZilberPink.PlotLift

/-!
# Single-valued horizontal flags on a power cover

The exponential cover supplies a parallel marking. Its
deck periods ensure that a local branch of the logarithm
gives the same marking as any other branch.
-/

namespace ZilberPink.Coordinates

open Set Filter PuncturedCube HorizontalExtension
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d r : ℕ} {M : ProjectiveModel X n} {g : Vec d → X}

namespace PuncturedCube

def Holomorphic (M : ProjectiveModel X n) (g : Vec d → X) : Prop :=
  ∀ t ∈ region d, M.Plot (fun s => g (t+s))

theorem Holomorphic.continuousOn (h : Holomorphic M g) : ContinuousOn (M.point ∘ g) (region d) :=
  ProjectiveModel.continuousOn_point_of_plots h

noncomputable def Holomorphic.expMap (h : Holomorphic M g) : C(logRegion d,M.Points) :=
  ⟨fun u => M.point (g (exp u.val)),h.continuousOn.comp_continuous
    (continuous_exp.comp continuous_subtype_val) (fun t => exp_mem.mpr t.property)⟩

theorem Holomorphic.shift (h : Holomorphic M g) (a : Fin d → ℤ) (t : logRegion d) :
    h.expMap (PuncturedCube.shift a t) = h.expMap t := congrArg (M.point ∘ g) (exp_shift a t)

theorem Holomorphic.power (h : Holomorphic M g) {m : ℕ} (hm : 0 < m) : Holomorphic M (g ∘ PuncturedCube.power m) := by
  intro t ht
  let f := fun s : Vec d => PuncturedCube.power m (t+s)
  have ha : AnalyticAt ℂ f 0 := (analyticAt_power m _).comp (analyticAt_const.add analyticAt_id)
  exact (h (f 0) (by simpa [f] using power_mem hm ht)).comp_at ha

end PuncturedCube

namespace Variation

variable (V : Variation M r) (h : PuncturedCube.Holomorphic M g)

def FiniteTurns : Prop :=
  ∀ i, IsOfFinOrder (V.parallelMark h.expMap (base d) (shift (Pi.single i 1) (base d)))

theorem finiteTurns_of_torsion {W : Set X} (hw : MapsTo g (region d) W)
    (ht : ∀ x : X, ∀ γ : Path (M.point x) (M.point x),
      (∀ t, M.value (γ t) ∈ W) → IsOfFinOrder (V.transportChange γ)) : V.FiniteTurns h := by
  intro i
  let a : Fin d → ℤ := Pi.single i 1
  let b := base d
  let F := h.expMap
  let x := M.value (F b)
  let δ := (PathConnectedSpace.somePath (shift a b) b).map F.continuous
  have he : M.point x = F (shift a b) := (h.shift a b).symm
  let γ := δ.cast he (show M.point x = F b from rfl)
  change IsOfFinOrder (V.transportChange δ)
  rw [V.transportChange_eq_of_same δ γ (fun _ => rfl)]
  exact ht x γ (fun t => hw (exp_mem.mpr ((PathConnectedSpace.somePath (shift a b) b) t).property))

theorem markedAt_of_local_transport {f : Vec d → X} {z : X} (A : Vec d → RationalChange r)
    {t : Vec d} (hg : M.Plot (fun s => f (t+s)))
    (γ : Path (M.point (f t)) (M.point z)) (he : V.transportChange γ = A t)
    (ha : ∀ᶠ y in 𝓝 t, ∃ h : f y ∈ V.patch (f t), A y = A t * V.transition h (V.covers (f y))) :
    MarkedAt V.weight V.label (V.Q z) (fun u => (A u).l * V.H (f u) (f u)) t := by
  have hp : Polarized V.weight V.label (V.Q z) ((A t).l * V.H (f t) (f t)) := by
    rw [← he]
    exact V.polarized_in_marking γ (V.covers (f t))
  have ht : Tendsto (fun s => t+s) (𝓝 0) (𝓝 t) := by
    simpa using (continuous_const.add continuous_id : Continuous (fun s => t+s)).tendsto 0
  obtain ⟨F,hF⟩ := V.transversality (f t) d (fun s => f (t+s)) hg ((ht.eventually ha).mono fun _ h => h.choose)
  refine ⟨hp,_,hF.of_change (A t).l (A t).det_left_ne_zero ?_⟩
  filter_upwards [ht.eventually ha] with s hs p
  obtain ⟨hy,he⟩ := hs
  simp only [Function.comp_apply,he,RationalChange.mul_l,mul_assoc]
  rw [← V.transition_step hy (V.covers _) p]
  unfold step
  rw [columnSpace_mul,columnSpace_mul]

theorem cube_power_marking [IrreducibleSpace X] (ht : V.FiniteTurns h) (z : X) :
    ∃ (m : ℕ) (H : Vec d → Mat r), 0 < m ∧ ∀ t ∈ region d,
      MarkedAt V.weight V.label (V.Q z) H t ∧
      ∃ γ : Path (M.point (g (power m t))) (M.point z), (V.transportedFrame γ).val = H t := by
  letI := M.pathConnected_points
  let F := h.expMap
  let b := base d
  obtain ⟨m,hm,hper⟩ := V.parallelMark_period F h.shift ht
  let η := PathConnectedSpace.somePath (F b) (M.point z)
  let A := fun t => V.transportChange η * V.parallelMark F b (logScale m t)
  let f := g ∘ power m
  refine ⟨m,fun t => (A t).l * V.H (f t) (f t),hm,fun t ht => ?_⟩
  let q := logScale m t
  have hq : F q = M.point (f t) := congrArg (M.point ∘ g) (exp_logScale hm ht)
  let δ := (PathConnectedSpace.somePath q b).map F.continuous
  let γ := (δ.trans η).cast hq.symm rfl
  have he : V.transportChange γ = A t := by
    rw [V.transportChange_eq_of_same γ (δ.trans η) (fun _ => rfl),V.transportChange_trans_mul]
    rfl
  refine ⟨V.markedAt_of_local_transport A (h.power hm t ht) γ he ?_,γ,?_⟩
  · obtain ⟨c,hc,hc₀,hc'⟩ := local_logScale hm ht
    have hcq : Tendsto c (𝓝 t) (𝓝 q) := by simpa only [hc₀] using hc.tendsto
    filter_upwards [hc',hcq.eventually (V.parallelMark_near F b q)] with y hy hmark
    obtain ⟨a,ha⟩ := hy.2
    have he' : F (c y) = M.point (f y) := congrArg (M.point ∘ g) hy.1
    have hv' : V.parallelMark F b (c y) = V.parallelMark F b (logScale m y) := by
      rw [ha]
      exact hper _ _
    simp only [he',hq,M.value_point,hv'] at hmark
    obtain ⟨hu,hv⟩ := hmark
    exact ⟨hu,by unfold A; rw [hv,mul_assoc]⟩
  exact congrArg (fun e : RationalChange r => e.l * V.H (f t) (f t)) he

end Variation
end ZilberPink.Coordinates
