import ZilberPink.ShortPowerInput
import ZilberPink.GenericSubmersion
import ZilberPink.UFLocalComponents

/-!
# Relative isolation and the period-fiber inequality

For this comparison only strict orbit growth under
enlargements inside the prescribed input is needed.
-/

namespace ZilberPink.Coordinates.CodimensionTest

open Set Module TopologicalSpace
noncomputable section
variable {A : ModelObj} {r : ℕ} (V : Variation A.M r) {Z Y : Subvariety A.X}

def OrbitGrowth (Z Y : Subvariety A.X) : Prop :=
  ∀ W ≤ Y, Z < W → V.data.a Z < V.data.a W

theorem relative_fiber (hle : Z ≤ Y) (hg : OrbitGrowth V Z Y) :
    sdim Y - V.data.p Y ≤ sdim Z - V.data.p Z := by
  obtain ⟨y,hy,hm⟩ := (V.group_isGreatest Z).1
  have hi := V.covers y
  have hG := V.markedGroup_rational hi
  have hd : finrank ℂ (lieSpace hG) = V.data.g Z := (V.chart_finrank hi).symm.trans hm
  have hZ := V.subset_transported_of_max_smooth A.smooth hy hi hm
  letI := A.M.noetherian
  let H := (Y : Set A.X) ∩ V.transported y (V.markedGroup y y)
  have hc : IsClosed H := Y.isClosed.inter (V.closedTransported A.smooth y y hi)
  have hz : Z ∈ maximalMembers (inside H) := by
    refine ⟨subset_inter hle hZ,fun W hW hzw => ?_⟩
    obtain ⟨u,hu,heq⟩ := (V.group_isGreatest W).1
    have hu' := (V.transported_rank hG (hW hu).2).trans_eq hd
    have ha := V.domain_eq_smooth A.smooth hzw.le (le_antisymm (V.group_mono hzw.le) (heq.symm.le.trans hu'))
    exact (hg W (hW.trans inter_subset_left) hzw).ne ha
  obtain ⟨D,hD,hn,hsub⟩ := exists_component_isolation hc hz
  obtain ⟨x,hx,hxD,hj⟩ := V.exists_joint_ranks A.smooth hD hn
  have hi' := V.covers x
  obtain ⟨L,he⟩ := A.M.exists_full_sheet (hle hx)
  obtain ⟨B⟩ := hj.2.2.1
  obtain ⟨P⟩ := A.smooth.2.exists_local_plot x
  obtain ⟨l,F,hF,hr⟩ := V.exists_flag_coordinates A.smooth hi'
  have hl : A.M.Near x (fun t => A.M.point t ∈ closure L.S → F t = F x → t ∈ (Z : Set A.X)) := by
    refine (hr.and (A.M.near_of_isOpen hD.isOpen_compl hxD)).mono fun t ht htL hFt => ?_
    have hY : t ∈ (Y : Set A.X) := by rw [he] at htL;exact htL
    have ho := V.fiber_le_orbit hi' (ht.1.1 hFt)
    exact (hsub ⟨hY,V.flagOrbit_subset_transported hi' (hZ hx) ho⟩).resolve_right ht.2
  have hU : A.M.Near x (fun t => ∀ C : A.M.ImmersedPlot Y t (Order.height Y).toNat,
      (finrank ℂ (fderiv ℂ (F ∘ C.g) 0).toLinearMap.range : ℤ) ≤ V.data.p Y) := by
    refine (hr.and (V.openPatch x x hi')).mono fun t ht C => ?_
    obtain ⟨S,hS⟩ := V.transversality x _ C.g C.plot
      (C.plot.eventually_of_near (V.openPatch x _ (C.center.symm ▸ ht.2)))
    rw [ht.1.2 _ _ _ C.center C.plot hS]
    exact V.flagRank_le_period C.plot C.lands (C.center.symm ▸ ht.2) hS
  have hf := L.fiber_rank_bound P B.toLocalPlot hF hl hU
  obtain ⟨S,hS⟩ := V.transversality x _ B.g B.plot
    (B.plot.eventually_of_near (V.openPatch x _ (B.center.symm ▸ hi')))
  rwa [hr.self.2 _ _ _ B.center B.plot hS,hj.2.2.2 _ B.toLocalPlot x hi' S hS] at hf

variable {V} {T : Set A.X}

theorem orbit_growth_source (h : Z ∈ optima V.data.e (inside T)) (hy : Y ∈ inside T) :
    OrbitGrowth V Z Y := by
  intro W hw hW
  have he := h.2 W (Subset.trans hw hy) hW
  have hd := sdim_strictMono A.smooth.1 hW
  change V.data.a Z - sdim Z < V.data.a W - sdim W at he
  omega

theorem orbit_growth_period (h : Z ∈ optima V.data.δ (inside T)) (hy : Y ∈ inside T) :
    OrbitGrowth V Z Y := by
  intro W hw hW
  have he := h.2 W (Subset.trans hw hy) hW
  have hd := V.period_mono hW.le
  unfold Data.δ at he
  omega

theorem period_optima_subset (V : Variation A.M r) (T : Set A.X) :
    optima V.data.δ (inside T) ⊆ optima V.data.e (inside T) := by
  intro Z h
  refine ⟨h.1,fun W hW hw => ?_⟩
  have he := h.2 W hW hw
  have hf := relative_fiber V hw.le (orbit_growth_period h hW)
  unfold Data.δ at he
  change V.data.a Z - sdim Z < V.data.a W - sdim W
  omega

end
end ZilberPink.Coordinates.CodimensionTest
