import ZilberPink.OrbitComponentAnalytic
import ZilberPink.OrbitComponentParts

/-!
# Regularity of an analytic covering over a regular base point

A local continuous lift has an analytic graph. This argument avoids
assuming an invertible derivative of the projection.
-/

namespace ZilberPink.SheetReturns

open Coordinates Set Filter Separation Precision.DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q : ℕ} {π : Fin n → Fin q} {b : ℕ}
open ComplexGerms

namespace CoordinateCover
variable (C : CoordinateCover π b)

theorem regularAt {d : ℕ} (x : C.total) (hz : ZerosAt C.total x.val)
    (h : RegularAt C.base (C.p x).val d) : RegularAt C.total x.val d := by
  classical
  let p := fun y : Vec q => y ∘ π
  have hp (u : Vec q) : AnalyticAt ℂ p u := analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp analyticAt_id (π i)
  obtain ⟨f,g,hf,hg,hf₀,he,hi⟩ := h
  obtain ⟨e,hx,heq⟩ := C.covering.isLocalHomeomorph x
  obtain ⟨W,hW,hw⟩ := isOpen_induced_iff.mp e.open_source
  have hW' : x.val ∈ W := (show x ∈ Subtype.val ⁻¹' W from hw.symm ▸ hx)
  let a := fun t => if h : f t ∈ C.base then (⟨f t,h⟩ : C.base) else C.p x
  have ha : ∀ᶠ t in 𝓝 0, (a t).val = f t := he.mono fun t ht => by simp [a,ht.1]
  have ha₀ : a 0 = C.p x := Subtype.ext (ha.self_of_nhds.trans hf₀)
  have hta : Tendsto a (𝓝 0) (𝓝 (e x)) := by
    apply tendsto_subtype_rng.mpr
    rw [← heq,← hf₀]
    exact hf.continuousAt.congr' (ha.mono fun _ h => h.symm)
  let l := fun t => (e.symm (a t)).val
  have hl₀ : l 0 = x.val := by simp only [l,ha₀,heq,e.left_inv hx]
  have hcl : ContinuousAt l 0 := by
    unfold ContinuousAt
    rw [hl₀]
    have ht := (e.symm.continuousAt (e.map_source hx)).tendsto.comp hta
    rw [e.left_inv hx] at ht
    exact (continuous_subtype_val.tendsto x).comp ht
  have hproj : ∀ᶠ t in 𝓝 0, p (l t) = f t := by
    filter_upwards [ha,hta.eventually (e.open_target.eventually_mem (e.map_source hx))] with t ht hw
    change (e.symm (a t)).val ∘ π = _
    rw [← C.projects,heq,e.right_inv hw,ht]
  let T := {v : Vec d × Vec q | p v.2 = f v.1}
  have hT : ZerosAt T (0,x.val) := by
    let F := fun (i : Fin n) (v : Vec d × Vec q) => p v.2 i - f v.1 i
    refine ⟨Finset.univ.image F,?_,.of_forall fun v => ?_⟩
    · rintro _ hv
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
      exact (analyticAt_pi_iff.mp ((hp _).comp analyticAt_snd) i).sub
        (analyticAt_pi_iff.mp (hf.comp_of_eq analyticAt_fst rfl) i)
    simp only [T,mem_setOf_eq,Finset.forall_mem_image,Finset.mem_univ,true_implies,F,sub_eq_zero,funext_iff]
  have hrec (t : Vec d) (y : Vec q) (hy : y ∈ C.total) (hy' : y ∈ W) (he : p y = f t) : l t = y := by
    let z : C.total := ⟨y,hy⟩
    have he' : (C.p z).val = f t := (C.projects z).trans he
    have hmem : f t ∈ C.base := he' ▸ (C.p z).property
    have ha' : a t = C.p z := Subtype.ext (by simp [a,hmem,he'])
    have hz' : z ∈ e.source := hw ▸ hy'
    change (e.symm (a t)).val = _
    rw [ha',heq,e.left_inv hz']
  have hl : AnalyticAt ℂ l 0 := by
    apply analyticAt_of_graph hcl
    rw [hl₀]
    refine ((hz.preimage analyticAt_snd rfl).inter hT).congr ?_
    filter_upwards [(continuous_fst.tendsto (0,x.val)).eventually hproj,
      (continuous_snd.tendsto (0,x.val)).eventually (hW.eventually_mem hW')] with v hv hw'
    change (v.2 ∈ C.total ∧ p v.2 = f v.1) ↔ l v.1 = v.2
    exact ⟨fun h => hrec _ _ h.1 hw' h.2,fun h => ⟨h ▸ (e.symm (a v.1)).property,h ▸ hv⟩⟩
  refine ⟨l,g ∘ p,hl,hg.comp_of_eq (hp _) (C.projects x).symm,hl₀,?_,?_⟩
  · filter_upwards [he,hproj] with t ht ht'
    exact ⟨(e.symm (a t)).property,by rw [Function.comp_apply,ht',ht.2]⟩
  rw [C.projects] at hi
  filter_upwards [(hp _).continuousAt.eventually hi,hW.eventually_mem hW'] with y hy hw' hy'
  let z : C.total := ⟨y,hy'⟩
  have hv : z.val ∘ π ∈ C.base := (C.projects z) ▸ (C.p z).property
  exact hrec _ y hy' hw' (hy hv).symm

theorem exists_regular_part {E : CoeffField} [NumberField E] [PreconnectedSpace C.base]
    (h : ArithmeticPiece E C.total) (hr : ∀ x ∈ C.base, ∃ d, RegularAt C.base x d) (x : C.total) :
    ∃ (D : C.Part) (P : PrimeChart.Spec q), D.cover.OverField E P ∧
      Affine.ideal E P = ArithmeticPiece.localIdeal E C.total x.val ∧
      ∀ y : C.total, y.val ∈ D.carrier ↔ ArithmeticPiece.localIdeal E C.total y.val = ArithmeticPiece.localIdeal E C.total x.val := by
  refine exists_field_part h (fun v hv => ?_) x
  let t : C.total := ⟨v,hv⟩
  obtain ⟨d,hd⟩ := hr _ (C.p t).property
  exact ArithmeticPiece.prime_of_regular E (C.regularAt t (h.zerosAt hv) hd)

end CoordinateCover
end
end ZilberPink.SheetReturns
