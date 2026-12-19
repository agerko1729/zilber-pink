import ZilberPink.GenericImmersion
import ZilberPink.ProjectiveTopology
import ZilberPink.CountableModelCharts
import ZilberPink.GermAnalytic
import ZilberPink.AnalyticImageBoundary

/-!
# Radial cones of codimension two sets

Local holomorphic coordinates add at most one parameter when
we allow all lines joining a fixed point to the omitted set.
We cover smooth pieces by countably many plots and repeat on
the smaller subvarieties left over.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter TopologicalSpace Module
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n d : ℕ} (M : ProjectiveModel X n)
    (q : X → Vec d) (b : Vec d)

private def ThinRays (S : Set X) : Prop :=
  ∃ T, ThinImage T ∧ ∀ y ∈ S, M.GermAnalytic q y → ∀ c : ℂ, b + c • (q y - b) ∈ T

private theorem thin_plot_rays {Y : Subvariety X} {x : X} {k : ℕ} (hx : x ∈ (Y : Set X))
    (h : M.GermAnalytic q x) (A : M.LocalPlot (Y : Set X) x k) (hk : k + 1 < d) :
    ∃ T, ThinImage T ∧ M.Near x (fun y => y ∈ (Y : Set X) → ∀ c : ℂ, b + c • (q y - b) ∈ T) := by
  obtain ⟨U,hU,ho,h₀⟩ := mem_nhds_iff.mp ((A.center.symm ▸ h).plot A.plot).eventually_analyticAt
  let W : Set (Vec (k+1)) := Fin.tail ⁻¹' U
  let F := fun z : Vec (k+1) => b + z 0 • (q (A.g (Fin.tail z)) - b)
  have hw : IsOpen W := ho.preimage (continuous_iff_continuousAt.mpr fun t => (analyticAt_tail t).continuousAt)
  have ha : AnalyticOnNhd ℂ F W := fun t ht =>
    analyticAt_const.add ((analyticAt_pi_iff.mp analyticAt_id 0).smul
      (((hU ht).comp_of_eq (analyticAt_tail t) rfl).sub analyticAt_const))
  have hn : ∀ t ∈ W, ¬ Function.Surjective (fderiv ℂ F t) := by
    intro t _ hs
    have hr := LinearMap.finrank_le_finrank_of_surjective (f := (fderiv ℂ F t).toLinearMap) hs
    exact hk.not_ge (by simpa only [finrank_pi,Fintype.card_fin] using hr)
  refine ⟨F '' W,thinImage_of_analytic hw ha hn,A.near_on_of_eventually hx ?_⟩
  filter_upwards [ho.mem_nhds h₀] with t ht c
  exact ⟨Fin.cons c t,ht,by simp [F]⟩

private theorem thin_regular_rays {Y : Subvariety X} {S : Set X} (hS : S ⊆ (Y : Set X))
    (hp : ∀ x ∈ S, ∃ k, k + 1 < d ∧ Nonempty (M.LocalPlot (Y : Set X) x k)) :
    M.ThinRays q b S := by
  let A := {z : M.Points | M.value z ∈ S ∧ M.GermAnalytic q (M.value z)}
  have he (z : A) : ∃ T, ThinImage T ∧ ∀ᶠ w in 𝓝 z.val, M.value w ∈ (Y : Set X) →
      ∀ c : ℂ, b + c • (q (M.value w) - b) ∈ T := by
    obtain ⟨k,hk,⟨L⟩⟩ := hp (M.value z.val) z.property.1
    obtain ⟨T,hT,ht⟩ := M.thin_plot_rays q b (hS z.property.1) z.property.2 L hk
    exact ⟨T,hT,(M.eventually_point_iff (M.value z.val) _).mpr ht⟩
  choose T hT ht using he
  let W (z : A) := {w | M.value w ∈ (Y : Set X) → ∀ c : ℂ, b + c • (q (M.value w) - b) ∈ T z}
  obtain ⟨R,hR,hr⟩ := (HereditarilyLindelofSpace.isLindelof A).elim_nhds_subcover'
    (fun z hz => W ⟨z,hz⟩) (fun z hz => ht ⟨z,hz⟩)
  refine ⟨⋃ z ∈ R, T z,ThinImage.biUnion hR (fun z _ => hT z),fun x hx ha c => ?_⟩
  obtain ⟨z,hz,hzx⟩ := mem_iUnion₂.mp (hr (show M.point x ∈ A from ⟨hx,ha⟩))
  exact mem_iUnion₂.mpr ⟨z,hz,hzx (hS hx) c⟩

private theorem thin_closed_rays [NoetherianSpace X] {S : Set X} (hs : IsClosed S)
    (h : ∀ Y : Subvariety X, (Y : Set X) ⊆ S → M.ThinRays q b Y) : M.ThinRays q b S := by
  obtain ⟨R,hR,hcl,hir,he⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hs
  let Y (t : R) : Subvariety X := ⟨t.val,hir _ t.property,hcl _ t.property⟩
  have ht (t : R) : (Y t : Set X) ⊆ S := he.symm ▸ subset_sUnion_of_mem t.property
  choose T hT hsub using fun t => h (Y t) (ht t)
  letI := hR.countable.to_subtype
  refine ⟨⋃ t, T t,ThinImage.iUnion hT,fun x hx ha c => ?_⟩
  obtain ⟨t,ht',hxt⟩ := mem_sUnion.mp (he ▸ hx)
  exact mem_iUnion.mpr ⟨⟨t,ht'⟩,hsub ⟨t,ht'⟩ x hxt ha c⟩

theorem exists_thin_radial [IrreducibleSpace X] {S : Set X} (hs : IsClosed S)
    (hd : ∀ Y : Subvariety X, (Y : Set X) ⊆ S → sdim Y + 2 ≤ d) :
    ∃ T, ThinImage T ∧ ∀ y ∈ S, M.GermAnalytic q y → ∀ c : ℂ, b + c • (q y - b) ∈ T := by
  letI := M.noetherian
  letI : WellFoundedLT (Subvariety X) :=
    StrictMono.wellFoundedLT (f := fun Y : Subvariety X => (⟨Y,Y.isClosed⟩ : Closeds X))
      (fun _ _ h => h)
  have wf : WellFounded ((· < ·) : Subvariety X → Subvariety X → Prop) := wellFounded_lt
  apply M.thin_closed_rays q b hs
  intro Y
  induction Y using wf.induction with
  | h Y ih =>
    intro hY
    obtain ⟨D,hD,hn,hp⟩ := M.generic_immersedPlot Y
    have hk : (Order.height Y).toNat + 1 < d := by
      have := hd Y hY
      unfold sdim at this
      omega
    obtain ⟨T,hT,ht⟩ := M.thin_regular_rays q b (S := (Y : Set X) \ D) diff_subset (fun x hx => by
      obtain ⟨L⟩ := hp x hx.1 hx.2
      exact ⟨_,hk,⟨L.toLocalPlot⟩⟩)
    obtain ⟨R,hR,hr⟩ := M.thin_closed_rays q b (Y.isClosed.inter hD) (fun Z hz => by
      have hlt : Z < Y := lt_iff_le_not_ge.mpr ⟨hz.trans inter_subset_left,fun h => hn (fun _ hx => (hz (h hx)).2)⟩
      exact ih Z hlt ((hz.trans inter_subset_left).trans hY))
    let P : Bool → Set (Vec d) := fun i => if i then T else R
    have hP : ∀ i, ThinImage (P i) := by rintro (_ | _) <;> assumption
    refine ⟨⋃ i, P i,ThinImage.iUnion hP,fun y hy ha c => ?_⟩
    by_cases he : y ∈ D
    · exact mem_iUnion.mpr ⟨false,hr y ⟨hy,he⟩ ha c⟩
    · exact mem_iUnion.mpr ⟨true,ht y ⟨hy,he⟩ ha c⟩

end ZilberPink.Coordinates.ProjectiveModel
