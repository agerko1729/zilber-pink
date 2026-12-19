import ZilberPink.ABMSector
import ZilberPink.ZTBasis

/-!
# Obtaining a sector marking by path lifting

An open convex domain for the transverse parameters
suffices. The reference lift at one point can be prescribed.
-/

namespace ZilberPink.Coordinates

open Set HalfplaneProduct PathCover
open scoped Topology
noncomputable section

theorem HalfplaneProduct.convex_upper (k : ℕ) : Convex ℝ (upper k) :=
  fun _ hx _ hy _ _ ha hb he i =>
    (convex_halfSpace_im_gt 0) (hx i) (hy i) ha hb he

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}
    {M : ProjectiveModel X n} {d k : ℕ} {x : X} {K U : Set (Vec d)}

theorem HolomorphicSector.exists_lift (hs : M.Smooth)
    (ho : IsOpen U) (hv : Convex ℝ U) (hK : K ⊆ U)
    (f : Vec d × Vec k → M.Points) (hc : ContinuousOn f (U ×ˢ upper k))
    (ha : ∀ p ∈ K, ∀ z ∈ upper k, ∀ i t, 0 < t.im →
      M.HolomorphicCurveAt (fun s => M.value (f (p,Function.update z i s))) t)
    (a : K) (b : Vec k) (hb : b ∈ upper k) (q : Total (M.point x)) (hq : q.proj = f (a,b)) :
    ∃ S : HolomorphicSector M x K k, S.lift (a,b) = q ∧
      ∀ (p : K) z, z ∈ upper k → (S.lift (p,z)).proj = f (p,z) := by
  classical
  let D := U ×ˢ upper k
  let c : D := ⟨(a,b),hK a.property,hb⟩
  haveI : ContractibleSpace D := (hv.prod (convex_upper k)).contractibleSpace ⟨_,c.property⟩
  haveI : LocPathConnectedSpace D := (ho.prod (isOpen_upper k)).locPathConnectedSpace
  let F : C(D,M.Points) := ⟨D.restrict f,continuousOn_iff_continuous_restrict.mp hc⟩
  obtain ⟨G,⟨hG,he⟩,_⟩ := (TraceBound.base_covering hs _).existsUnique_continuousMap_lifts F c q hq
  let L := fun t : K × Vec k => if h : t.2 ∈ upper k then G ⟨(t.1,t.2),hK t.1.property,h⟩ else q
  have hl (p : K) z (hz : z ∈ upper k) : (L (p,z)).proj = f (p,z) := by
    rw [show L (p,z) = G ⟨(p,z),hK p.property,hz⟩ from dif_pos hz]
    exact congrFun he _
  have ht : ContinuousOn L (univ ×ˢ upper k) := by
    rw [continuousOn_iff_continuous_restrict]
    let t : ((univ : Set K) ×ˢ upper k) → D :=
      fun y => ⟨(y.val.1,y.val.2),hK y.val.1.property,y.property.2⟩
    have hh : Continuous t := by unfold t; fun_prop
    apply (G.continuous.comp hh).congr
    intro y
    symm
    exact dif_pos y.property.2
  refine ⟨⟨L,ht,?_⟩,(dif_pos hb).trans hG,hl⟩
  intro p z hz i t ht'
  apply (ha _ p.property _ hz i t ht').congr
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds ht'] with w hw
  exact congrArg M.value (hl p _ (update_upper hz i hw)).symm

end
end ZilberPink.Coordinates
