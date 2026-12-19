import ZilberPink.ExtensionGeometryRadial
import ZilberPink.ExtensionGeometryStar
import ZilberPink.ExtensionGeometryVariation
import ZilberPink.YPMonodromy

/-!
# Local monodromy across a set of codimension at least two

The punctured parameter balls carry no nontrivial loop classes.
Thus any polarized integral variation extends, independently of
the shape of the omitted algebraic subset.
-/

namespace ZilberPink.Coordinates

open Set Filter Metric Topology
open scoped Topology

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {U : Set X} {ho : IsOpen U}

namespace ProjectiveModel

theorem exists_null_loops_near (hs : M.Smooth) (ho : IsOpen U)
    (hd : ∀ Y : Subvariety X, (Y : Set X) ⊆ Uᶜ → sdim Y + 2 ≤ sdim (whole X)) (x : X) :
    ∃ W : Set X, M.Near x (· ∈ W) ∧
      ∀ y : U, ∀ γ : Path ((M.restrictOpen ho).point y) ((M.restrictOpen ho).point y),
      (∀ t, ((M.restrictOpen ho).value (γ t)).val ∈ W) → γ.Homotopic (.refl _) := by
  let d := (Order.height (whole X)).toNat
  obtain ⟨A⟩ := hs.2.immersedPlot x
  let q := A.q ∘ M.chart A.j
  have hj : M.rep x A.j ≠ 0 := by simpa only [A.center] using A.chart.self_of_nhds
  have ha : M.GermAnalytic q x := ⟨A.j,hj,A.q,A.analytic,M.near_of_forall x fun _ => rfl⟩
  have hq : q x = 0 := by simpa only [q,Function.comp_apply,A.center] using A.eventually_parameters.self_of_nhds
  have hg := A.plot.eventually_of_near (A.center.symm ▸ ha.near)
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (A.plot.eventually_plot.and (hg.and A.eventually_parameters))
  let B := ball (0 : Vec d) ε
  have hc : ContinuousOn (M.point ∘ A.g) B := continuousOn_point_of_plots (fun _ h => (hb h).1)
  let D := B ∩ A.g ⁻¹' U
  have hD : IsOpen D := by
    apply isOpen_iff_mem_nhds.mpr
    rintro z ⟨hz,hu⟩
    have he := isOpen_ball.mem_nhds hz
    exact inter_mem he ((hc.continuousAt he) ((ho.preimage M.continuous_value).mem_nhds hu))
  have hsub (z : D) : Subsingleton (FundamentalGroup D z) := by
    obtain ⟨T,hT,ht⟩ := M.exists_thin_radial q z.val ho.isClosed_compl hd
    apply PathCover.subsingleton_of_thin_radial (convex_ball _ _) hD inter_subset_left z hT
    rintro u ⟨hu,hn⟩ c
    have he : q (A.g u) = u := (hb hu).2.2
    rw [← he]
    exact ht _ (fun h => hn ⟨hu,h⟩) (hb hu).2.1 c
  let N := M.restrictOpen ho
  let f : D → N.Points := fun z => N.point ⟨A.g z.val,z.property.2⟩
  have hf : Continuous f := (M.sameCoordinates_restrictOpen ho).isEmbedding_points.isInducing.continuous_iff.mpr
    (hc.comp_continuous continuous_subtype_val (fun z : D => z.property.1))
  let W := {y | M.GermAnalytic q y ∧ q y ∈ B ∧ A.g (q y) = y}
  have he : M.Near x (fun y => q y ∈ B) := (M.eventually_point_iff x (fun y => q (M.value y) ∈ B)).mp
    (ha.continuousAt (show B ∈ 𝓝 (q x) by rw [hq]; exact ball_mem_nhds _ hε))
  have hW : M.Near x (· ∈ W) := ha.near.and (he.and (A.recovers.mono (fun y hy => (hy (mem_univ y)).2)))
  refine ⟨W,hW,fun y γ hγ => ?_⟩
  let i := (M.sameCoordinates_restrictOpen ho).regular.onPoints
  have hmem (v : U) (hv : v.val ∈ W) : q v.val ∈ D := ⟨hv.2.1,by change A.g (q v.val) ∈ U; rw [hv.2.2]; exact v.property⟩
  have hy : y.val ∈ W := by simpa using hγ 0
  let z : D := ⟨q y.val,hmem y hy⟩
  have hcont : Continuous (fun t => q (N.value (γ t)).val) :=
    continuous_iff_continuousAt.mpr fun t => (hγ t).1.continuousAt.comp_of_eq
      ((i.continuous.comp γ.continuous).continuousAt (x := t)) rfl
  let δ : Path z z :=
    { toFun := fun t => ⟨q (N.value (γ t)).val,hmem _ (hγ t)⟩
      continuous_toFun := hcont.subtype_mk _
      source' := Subtype.ext (congrArg (fun u => q (N.value u).val) γ.source)
      target' := Subtype.ext (congrArg (fun u => q (N.value u).val) γ.target) }
  have hd' : δ.Homotopic (.refl z) := Path.Homotopic.Quotient.eq.mp
    ((hsub z).elim (Path.Homotopic.Quotient.mk δ) (Path.Homotopic.Quotient.mk (.refl z)))
  have hy' : N.point y = f z := congrArg N.point (Subtype.ext hy.2.2.symm)
  have hγ' : (δ.map hf).cast hy' hy' = γ := by
    ext t
    exact congrArg N.point (Subtype.ext (hγ t).2.2)
  have h₀ : ((Path.refl z).map hf).cast hy' hy' = Path.refl (N.point y) := by ext t; exact hy'.symm
  rw [← hγ',← h₀]
  exact (hd'.map ⟨f,hf⟩).pathCast hy' hy'

end ProjectiveModel

namespace Variation

theorem trivialLocalMonodromy_of_codimension (V : Variation (M.restrictOpen ho) r) (hs : M.Smooth)
    (hd : ∀ Y : Subvariety X, (Y : Set X) ⊆ Uᶜ → sdim Y + 2 ≤ sdim (whole X)) :
    V.TrivialLocalMonodromy := by
  intro x _
  obtain ⟨W,hW,h⟩ := M.exists_null_loops_near hs ho hd x
  exact ⟨W,hW,fun y γ hγ => (V.transportChange_homotopic (h y γ hγ)).trans (V.transportChange_refl _)⟩

theorem exists_extension_of_codimension [Nonempty U] (V : Variation (M.restrictOpen ho) r) (hs : M.Smooth)
    (hd : ∀ Y : Subvariety X, (Y : Set X) ⊆ Uᶜ → sdim Y + 2 ≤ sdim (whole X)) :
    ∃ W : Variation M r, W.restrictOpen ho = V :=
  (V.trivialLocalMonodromy_iff hs).mp (V.trivialLocalMonodromy_of_codimension hs hd)

end Variation

end ZilberPink.Coordinates
