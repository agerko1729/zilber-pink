import ZilberPink.RiemannArithmeticMatches

namespace ZilberPink.RiemannCover

open PathCover Function Set Filter
open scoped Topology
noncomputable section

variable {P Q R : Finset ℂ} {n m : ℕ}

namespace Substitution

variable {z : punctured P} (hP : Enough P) {σ : baseAut z}

def Test.condition (t : Test σ) (a : Completed z) : Set (Completed z) :=
  {b | t.conjugate.lift σ.property.1 (t.M.turn z a t.point) =
    t.N.turn z b (t.conjugate.lift σ.property.1 t.point)}

theorem Test.closed (t : Test σ) (a : Completed z) : IsClosed (t.condition a) :=
  isClosed_eq continuous_const (t.N.continuous_turn z _)

private theorem common (s : Finset (Test σ)) :
    ∃ U : FiniteIndexNormalSubgroup (Loops z), ∀ t ∈ s, U.toSubgroup ≤ (t.N.permutes z).ker := by
  let L (i : s) := (i.val.N.permutes z).ker
  haveI (i : s) : (L i).FiniteIndex := Subgroup.finiteIndex_ker _
  haveI : (⨅ i, L i).FiniteIndex := Subgroup.finiteIndex_iInf fun i => inferInstance
  haveI : (⨅ i, L i).Normal := Subgroup.normal_iInf_normal fun i => inferInstance
  exact ⟨FiniteIndexNormalSubgroup.ofSubgroup (⨅ i, L i),fun t ht => iInf_le L ⟨t,ht⟩⟩

include hP in
theorem simultaneous (a : Completed z) (s : Finset (Test σ)) :
    ∃ g : Loops z, ∀ t ∈ s, Trace.eta _ g ∈ t.condition a := by
  obtain ⟨U,hU⟩ := common s
  obtain ⟨n,M,x,hM,hi,hx⟩ := hP.realize z U
  letI := hi
  obtain ⟨N,e⟩ := hM (σ⁻¹).val (σ⁻¹).property.2
  let hz := (σ⁻¹).property.1
  obtain ⟨y,hy⟩ := e.lift_surjective hz (N.turn z a (e.lift hz x))
  obtain ⟨g,hg⟩ := M.permutes_reaches z (u := x) (v := y) (PathConnectedSpace.joined _ _)
  let b := Trace.eta _ g
  have he : e.lift hz (M.turn z b x) = N.turn z a (e.lift hz x) := by rw [show M.turn z b = _ from M.turn_eta z g,hg,hy]
  refine ⟨g,fun t ht => ?_⟩
  let d := t.conjugate
  let v := d.lift σ.property.1 t.point
  have hl (w : Loops z) (hw : M.permutes z w x = x) : t.N.permutes z w v = v := by
    have hh := (hx w 1).mp (by simpa using hw)
    have hmem : w ∈ U.toSubgroup := (QuotientGroup.eq_one_iff _).mp (by simpa using hh)
    have ht' := hU t ht hmem
    rw [show t.N.permutes z w = 1 from ht']
    rfl
  obtain ⟨H,hH⟩ := Arrow.exists_of_loop_le x v hl
  have hv (u : t.M.layer z) : d.symm.lift hz (d.lift σ.property.1 u) = u :=
    Subtype.ext (d.symm_map _)
  let J := H.conjugate e d.symm
  have hn (u : M.layer z) : J.layer (e.lift hz u) = d.symm.lift hz (H.layer u) :=
    e.lift_natural hz H d.symm u
  have hh := congrArg J.layer he
  rw [hn,H.natural,J.natural,hn,hH,show d.symm.lift hz v = t.point from hv _] at hh
  change d.lift σ.property.1 (t.M.turn z a t.point) = t.N.turn z b v
  apply d.symm.lift_injective hz
  rw [hv]
  exact hh.symm

include hP in
theorem exists_matches (σ : baseAut z) (a : Completed z) : ∃ b, Matches σ a b := by
  let T := fun t : Test σ => t.condition a
  have hf (s : Finset (Test σ)) : (univ ∩ ⋂ t ∈ s, T t).Nonempty := by
    obtain ⟨g,hg⟩ := simultaneous hP a s
    exact ⟨Trace.eta _ g,mem_univ _,mem_iInter₂.mpr hg⟩
  obtain ⟨b,_,hb⟩ := isCompact_univ.inter_iInter_nonempty T (fun t => t.closed a) hf
  exact ⟨b,fun n M N h x => mem_iInter.mp hb ⟨n,M,N,h,x⟩⟩

end Substitution

end
end ZilberPink.RiemannCover
