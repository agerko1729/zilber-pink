import ZilberPink.BKUAnchorGerm
import ZilberPink.BKUAnchorMark
import ZilberPink.SmoothMarkedDescent

/-!
# Approximating maximal Hodge groups by arithmetic conjugates
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

variable {B : ModelObj} {r : ℕ}

private theorem avoiding_near {X : Type} [TopologicalSpace X] [T1Space X] [IrreducibleSpace X] {n : ℕ}
    (M : ProjectiveModel X n) (Y : Subvariety X) {x : X} (hx : x ∈ (Y : Set X)) {P : X → Prop}
    (hp : M.Near x P) {S : Set (Set X)} (hc : S.Countable) (h : ∀ D ∈ S, IsClosed D ∧ ¬ (Y : Set X) ⊆ D) :
    ∃ t ∈ (Y : Set X), P t ∧ t ∉ ⋃₀ S := by
  letI := M.locallyCompactSpace_points
  let A := M.value ⁻¹' (Y : Set X)
  haveI : LocallyCompactSpace A := (Y.isClosed.preimage M.continuous_value).locallyCompactSpace
  haveI : Countable S := hc.to_subtype
  let V := fun D : S => (M.value ∘ (Subtype.val : A → M.Points)) ⁻¹' D.valᶜ
  have ho (D : S) : IsOpen (V D) :=
    (h _ D.property).1.isOpen_compl.preimage (M.continuous_value.comp continuous_subtype_val)
  have hd (D : S) : Dense (V D) := by
    intro t
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    have he : Subtype.val '' V D = M.value ⁻¹' ((Y : Set X) \ D.val) := by
      ext w
      exact ⟨fun ⟨s,hs,he⟩ => he ▸ ⟨s.property,hs⟩,fun hw => ⟨⟨w,hw.1⟩,hw.2,rfl⟩⟩
    rw [he,M.closure_diff (h _ D.property).1 (h _ D.property).2]
    exact t.property
  let b : A := ⟨M.point x,hx⟩
  have hn : ∀ᶠ t : A in 𝓝 b, P (M.value t.val) :=
    (continuous_subtype_val.tendsto b).eventually ((M.eventually_point_iff _ _).mpr hp)
  obtain ⟨t,ht,ht'⟩ := mem_closure_iff_nhds.mp (dense_iInter_of_isOpen ho hd b) _ hn
  exact ⟨M.value t.val,t.property,ht,fun ⟨D,hD,hw⟩ => mem_iInter.mp ht' ⟨D,hD⟩ hw⟩

namespace Variation

variable (V : Variation B.M r) (hb : B.M.StableOverAlgebraics) (z : B.X)
    {P : B.X → Prop} {x i : B.X}

theorem exists_max_conjugate_near (hx : x ∈ (hb.envelope (ZilberPink.point z) : Set B.X)) (hp : B.M.Near x P) :
    ∃ σ : ArithmeticAut, P (hb.act σ z) ∧ V.dimPointLie (hb.act σ z) = V.data.g (hb.envelope (ZilberPink.point z)) := by
  let Y := hb.envelope (ZilberPink.point z)
  obtain ⟨C,hc,hs,hm⟩ := V.very_general_group (V.closedTransported B.smooth) Y
  obtain ⟨t,ht,hw,hn⟩ := avoiding_near B.M Y hx hp
    ((B.M.arithmeticExceptional_countable (Y : Set B.X)).union hc) (by
      rintro D (h | h)
      · exact ⟨B.M.isClosed_of_described h.1,h.2⟩
      exact hs D h)
  have he := B.M.arithmeticClosure_singleton_eq ht (by
    rintro ⟨D,hD,hx⟩
    exact hn ⟨D,Or.inl hD,hx⟩)
  have hg := (hm t ht).mpr (by
    rintro ⟨D,hD,hx⟩
    exact hn ⟨D,Or.inr hD,hx⟩)
  have ha : hb.envelope (ZilberPink.point t) = Y :=
    (SetLike.coe_injective he).trans ((hb.envelope_eq_iff Y).mpr (hb.envelope_defined _))
  obtain ⟨σ,hσ⟩ := hb.exists_act_of_closure_eq (show B.M.arithmeticClosure {z} = B.M.arithmeticClosure {t} from
    congrArg (fun L : Subvariety B.X => (L : Set B.X)) ha.symm)
  exact ⟨σ,hσ.symm ▸ hw,hσ.symm ▸ hg⟩

theorem exists_chartLie_le_conjugate (hx : x ∈ (hb.envelope (ZilberPink.point z) : Set B.X))
    (hi : x ∈ V.patch i) (hp : B.M.Near x P) :
    ∃ (σ : ArithmeticAut) (h : hb.act σ z ∈ V.patch i), P (hb.act σ z) ∧ V.chartLieSpace hi ≤ V.chartLieSpace h := by
  obtain ⟨y,hy,hy',hn,hg,hm,_,_⟩ := V.exists_max_group_near_smooth B.smooth hx hi hp.near
  have hr := V.near_markedGroup_of_max_smooth B.smooth hy' hm
  obtain ⟨σ,⟨hs,ht⟩,hσ⟩ := V.exists_max_conjugate_near hb z hy (hn.and hr)
  obtain ⟨ht',he⟩ := ht (hb.mapsTo_envelope _ σ (hb.le_envelope _ (mem_singleton z)))
  have hu : V.chartLieSpace ht' = V.chartLieSpace hy' := Submodule.eq_of_le_of_finrank_eq
    (lieSpace_mono _ _ he) ((V.chart_finrank ht').symm.trans (hσ.trans (hm.symm.trans (V.chart_finrank hy'))))
  exact ⟨σ,ht',hs,hu.symm ▸ lieSpace_mono _ _ hg⟩

end Variation

end
end ZilberPink.Coordinates
