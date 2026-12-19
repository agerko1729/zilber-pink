import ZilberPink.YGDisk
import ZilberPink.YGGradientBound
import ZilberPink.YGProduct

/-!
# Compact sublevels above a planar compact set

Low energy fibers over the compact set must be finite
at twice the threshold. The gradient bound controls the
energy of a lift at the center of a small disk.
-/

namespace ZilberPink.Energy

open Set MeasureTheory Filter Function Metric
open scoped Topology

noncomputable section

variable {Ω : Type*} [TopologicalSpace Ω] {U : Set ℂ} {π : Ω → U} {D : Disk}

namespace DiskLift

theorem exists_through (hc : IsCoveringMap π) (hD : D.region ⊆ U)
    {x : Ω} (hx : (π x).val ∈ D.region) : ∃ L : DiskLift π D, L.lift (π x).val = x := by
  let j : C(ℂ,U) := ⟨fun z => ⟨D.clip z,hD (D.clip_mem z)⟩,D.continuous_clip.subtype_mk _⟩
  have hj : π x = j (π x).val := Subtype.ext (Disk.clip_eq hx).symm
  obtain ⟨L,⟨h₀,hL⟩,_⟩ := hc.existsUnique_continuousMap_lifts j (π x).val x hj
  exact ⟨⟨L,L.continuous,fun z hz => (congrArg Subtype.val (congrFun hL z)).trans (Disk.clip_eq hz)⟩,h₀⟩

end DiskLift

namespace PlaneAtlas

variable {A : PlaneAtlas Ω} {e : Ω → ℝ} {B : Set ℂ} {K : ℝ}

def sublevel (A : PlaneAtlas Ω) (B : Set ℂ) (e : Ω → ℝ) (K : ℝ) : Set Ω :=
  A.proj ⁻¹' B ∩ e ⁻¹' Iic K

theorem test_support {ψ : ℂ → ℝ} (hb : IsClosed B) (he : Continuous e)
    (hs : ∀ x, ψ (A.proj x) ≠ 0 → A.proj x ∈ B) (hK : 0 < K) :
    tsupport (A.test K ψ e) ⊆ A.sublevel B e K := by
  refine closure_minimal ?_ ((hb.preimage A.cont).inter (isClosed_Iic.preimage he))
  intro x hx
  have hm : ψ (A.proj x) ≠ 0 ∧ Cutoff.energy K (Real.log (e x)) ≠ 0 := mul_ne_zero_iff.mp hx
  exact ⟨hs x hm.1,le_of_not_gt fun h => hm.2 (Cutoff.energy_zero hK h.le)⟩

theorem compact_sublevel_of_disks (ho : IsOpen U) (hc : IsCoveringMap π) (he : Continuous e) (hb : IsCompact B)
    (hf : ∀ z ∈ B, {x | (π x).val = z ∧ e x ≤ 2*K}.Finite)
    (hdisks : ∀ z ∈ B, ∃ D : Disk, D.center = z ∧ D.region ⊆ U ∧
      ∀ L : DiskLift π D, ∀ w ∈ D.region, e (L.lift z) ≤ 2*e (L.lift w)) :
    IsCompact ((ofCovering ho hc).sublevel B e K) := by
  classical
  let A := ofCovering ho hc
  have hl (z : ℂ) (hz : z ∈ B) : ∃ V ∈ 𝓝 z, ∃ S : Set Ω, IsCompact S ∧ A.sublevel V e K ⊆ S := by
    obtain ⟨D,hd,hu,hcomp⟩ := hdisks z hz
    subst z
    let C := {x | (π x).val = D.center ∧ e x ≤ 2*K}
    have hx (x : C) := exists_diskLift hc hu x.property.1
    choose L hL using hx
    letI : Finite C := (hf D.center hz).to_subtype
    refine ⟨D.region,closedBall_mem_nhds _ D.pos,⋃ x, (L x).region,isCompact_iUnion fun x => (L x).compact,?_⟩
    rintro y ⟨hy,hK⟩
    obtain ⟨M,hM⟩ := DiskLift.exists_through hc hu hy
    have hm := hcomp M (π y).val hy
    rw [hM] at hm
    have h₀ : D.center ∈ D.region := mem_closedBall_self D.pos.le
    let x : C := ⟨M.lift D.center,M.proj _ h₀,hm.trans (mul_le_mul_of_nonneg_left hK (by norm_num))⟩
    have hh := (L x).agree M hc ⟨h₀,h₀⟩ (hL x)
    exact mem_iUnion_of_mem x ⟨(π y).val,hy,(hh ⟨hy,hy⟩).trans hM⟩
  choose V hv S hS hs using fun z : B => hl z.val z.property
  obtain ⟨t,ht⟩ := hb.elim_finite_subcover (fun z => interior (V z)) (fun _ => isOpen_interior)
    (fun z hz => mem_iUnion_of_mem ⟨z,hz⟩ (mem_interior_iff_mem_nhds.mpr (hv ⟨z,hz⟩)))
  refine (t.isCompact_biUnion fun i _ => hS i).of_isClosed_subset
    ((hb.isClosed.preimage A.cont).inter (isClosed_Iic.preimage he)) ?_
  rintro x ⟨hx,hK⟩
  obtain ⟨i,hi,hm⟩ := mem_iUnion₂.mp (ht hx)
  exact mem_iUnion₂_of_mem hi (hs i ⟨show A.proj x ∈ V i from interior_subset hm,hK⟩)

variable [MeasurableSpace Ω] [BorelSpace Ω] [T2Space Ω] {μ : Measure Ω} {ρ : ℂ → ℝ}

def GradientBound (A : PlaneAtlas Ω) (μ : Measure Ω) (e : Ω → ℝ) (ρ : ℂ → ℝ) : Prop :=
  ∀ K, IsCompact K → ∀ᵐ x ∂μ.restrict K, ‖A.diff (Real.log ∘ e) x‖ ≤ ρ (A.proj x)

theorem GradientBound.lipschitz {g : ℂ → Ω} (h : A.GradientBound μ e ρ) (ha : A.EuclideanArea μ)
    (he : A.Regular e) (hp : ∀ x, 0 < e x) (hs : A.SectionOn D g) {L : NNReal} (hL : ∀ z ∈ D.region, ρ z ≤ L) :
    LipschitzOnWith L ((Real.log ∘ e) ∘ g) D.region := by
  have hr : A.Regular (Real.log ∘ e) := he.comp fun x => Real.contDiffAt_log.mpr (hp x).ne'
  refine D.lipschitzOn_of_ae_bound (hs.regular hr) ?_
  have hd := hs.norm_deriv_le ha (h _ (D.compact.image hs.continuous))
  filter_upwards [ae_restrict_mem D.measurable,hd] with z hz hz'
  exact hz'.trans (hL z hz)

theorem compact_sublevel (ho : IsOpen U) (hc : IsCoveringMap π)
    (ha : (ofCovering ho hc).EuclideanArea μ) (he : (ofCovering ho hc).Regular e) (hp : ∀ x, 0 < e x)
    (hd : (ofCovering ho hc).GradientBound μ e ρ) (hρ : ContinuousOn ρ U)
    (hb : IsCompact B) (hbu : B ⊆ U) (hf : ∀ z ∈ B, {x | (π x).val = z ∧ e x ≤ 2*K}.Finite) :
    IsCompact ((ofCovering ho hc).sublevel B e K) := by
  refine compact_sublevel_of_disks ho hc he.continuous hb hf fun z hz => ?_
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds (hbu hz))
  obtain ⟨M,hM⟩ := (isCompact_closedBall z r).exists_bound_of_continuousOn (hρ.mono hs)
  let L := ‖M‖₊ + 1
  have hL : 0 < (L:ℝ) := by unfold L; positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let D : Disk := ⟨z,min r (Real.log 2 / L),lt_min hr (div_pos hl hL)⟩
  have hm : D.region ⊆ closedBall z r := closedBall_subset_closedBall (min_le_left _ _)
  have hbound (w : ℂ) (hw : w ∈ D.region) : ρ w ≤ L := by
    have hv := hM w (hm hw)
    change ρ w ≤ ‖M‖ + 1
    rw [Real.norm_eq_abs] at hv ⊢
    linarith [le_abs_self (ρ w),le_abs_self M]
  refine ⟨D,rfl,hm.trans hs,fun F w hw => ?_⟩
  have hk := hd.lipschitz ha he hp (sectionOn_of_diskLift ho hc F) hbound
  have ht := hk.dist_le_mul z (mem_closedBall_self D.pos.le) w hw
  have hu : dist z w ≤ Real.log 2 / L :=
    (dist_comm z w).le.trans ((show dist w z ≤ D.radius from hw).trans (min_le_right _ _))
  have hv := (le_div_iff₀ hL).mp hu
  have hh : |Real.log (e (F.lift z)) - Real.log (e (F.lift w))| ≤ Real.log 2 := by
    rw [Real.dist_eq] at ht
    exact ht.trans (by rwa [mul_comm])
  apply (Real.log_le_log_iff (hp _) (mul_pos (by norm_num) (hp _))).mp
  rw [Real.log_mul (by norm_num) (hp _).ne']
  exact sub_le_iff_le_add.mp ((le_abs_self _).trans hh)

end PlaneAtlas
end
end ZilberPink.Energy
