import ZilberPink.CharacterLoopDrift
import ZilberPink.CharacterTransport
import ZilberPink.CharacterInvariant

/-!
# Constancy of transported trace evaluations along continuous loop families
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover unitInterval
namespace Family
variable {B A : Type} [TopologicalSpace B] {q : ℕ} (D : Family B q)
    (γ : C(I,(D.sheets A).Total)) (α : ∀ s : I, Path (D.X (γ s).proj).w (D.X (γ s).proj).w)
    (hα : Continuous (fun p : I × I => (α p.1 p.2).val))

include hα in
theorem local_drift (s : I) (i : Fin q) :
    ∀ᶠ u in 𝓝 s, ∀ t : I,
      ‖(α u t).val - D.branch (γ s).proj (γ u).proj i - ((α s t).val-D.sites (γ s).proj i)‖ ≤
        (1/2:ℝ)*‖(α s t).val-D.sites (γ s).proj i‖ := by
  let f := fun p : I × I => (α p.1 p.2).val - D.branch (γ s).proj (γ p.1).proj i
  let g := fun t => (α s t).val-D.sites (γ s).proj i
  have hc : Continuous g := (continuous_subtype_val.comp (α s).continuous).sub continuous_const
  have hb : ContinuousAt (fun u => D.branch (γ s).proj (γ u).proj i) s := (continuousAt_pi.mp (D.local_branch (γ s).proj).self_of_nhds.1 i).comp_of_eq
    (((D.sheets A).continuous_proj.comp γ.continuous).continuousAt (x := s)) rfl
  have hz (t : I) : g t ≠ 0 := by
    intro he
    have hp : D.sites (γ s).proj i ∈ ((D.X (γ s).proj).P : Set ℂ) := by rw [← D.cover]; exact mem_range_self i
    exact (α s t).property (show (α s t).val ∈ ((D.X (γ s).proj).P : Set ℂ) by rwa [sub_eq_zero.mp he])
  have hh : ∀ᶠ u in 𝓝 s, ∀ t ∈ (univ : Set I), ‖f (u,t)-g t‖ < (1/2:ℝ)*‖g t‖ := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro t _
    have hf : ContinuousAt f (s,t) := hα.continuousAt.sub (hb.comp_of_eq continuous_fst.continuousAt rfl)
    have hg : ContinuousAt (fun p : I × I => g p.2) (s,t) := (hc.comp continuous_snd).continuousAt
    refine (hf.sub hg).norm.eventually_lt (continuousAt_const.mul hg.norm) ?_
    have he : f (s,t) = g t := by unfold f g; rw [D.center]
    change ‖f (s,t)-g t‖ < (1/2:ℝ)*‖g t‖
    rw [he,sub_self,norm_zero]
    exact mul_pos (by norm_num) (norm_pos_iff.mpr (hz t))
  exact hh.mono fun _ h t => (h t (mem_univ t)).le

include hα in
theorem trace_continuation : IsLocallyConstant (fun s => (γ s).label (.fromPath (.mk (α s)))) := by
  refine (IsLocallyConstant.iff_eventually_eq _).mpr fun s => ?_
  filter_upwards [(γ.continuous.tendsto s).eventually ((D.sheets A).eventually_point (γ s)),
    eventually_all.mpr (D.local_drift γ α hα s)] with u hu hd
  obtain ⟨k,hk⟩ := hu
  let C := D.chart (γ s).proj
  let e := C.e (γ u).proj k
  have hh : (e.onPath (α s)).Homotopic (α u) := by
    apply e.homotopic_of_drift _ _ (C.isSmall _ k)
    intro p hp t
    obtain ⟨i,rfl⟩ := show p ∈ range (D.sites (γ s).proj) by rwa [D.cover]
    rw [show e.map _ = D.branch _ _ i from C.values _ k i]
    exact hd i t
  have hr : (γ u).label = transfer e.loops (γ s).label := eq_of_heq (Sheets.Total.mk.inj hk).2
  have he : e.loops (.fromPath (.mk (α s))) = .fromPath (.mk (α u)) := by
    rw [e.loops_apply]
    exact Path.Homotopic.Quotient.eq.mpr hh
  rw [hr,← he]
  exact congrArg _ (e.loops.symm_apply_apply _)

end Family

end
end ZilberPink.Energy.Characters
