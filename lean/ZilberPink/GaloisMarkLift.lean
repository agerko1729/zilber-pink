import ZilberPink.GaloisMarkTransport

/-! One profinite correction to a path works simultaneously for every conjugated covering. -/

namespace ZilberPink.RiemannCover

open PathCover Set Function Filter
open scoped Topology
noncomputable section

namespace Substitution
variable {P : Finset ℂ} {x y : punctured P} (γ : Path x y) (σ : baseAut x)
  (hy : σ.val y.val = y.val)

def testPath (t : Test σ) : Set (Completed y) :=
  {a | t.N.turn y a (t.N.travel γ (t.conjugate.lift σ.property.1 t.point)) =
    t.conjugate.lift hy (t.M.travel γ t.point)}

private theorem path_common (s : Finset (Test σ)) :
    ∃ U : FiniteIndexNormalSubgroup (Loops x), ∀ t ∈ s, U.toSubgroup ≤ (t.N.permutes x).ker := by
  let L (i : s) := (i.val.N.permutes x).ker
  haveI (i : s) : (L i).FiniteIndex := Subgroup.finiteIndex_ker _
  haveI : (⨅ i, L i).FiniteIndex := Subgroup.finiteIndex_iInf fun i => inferInstance
  haveI : (⨅ i, L i).Normal := Subgroup.normal_iInf_normal fun i => inferInstance
  exact ⟨FiniteIndexNormalSubgroup.ofSubgroup (⨅ i, L i),fun t ht => iInf_le L ⟨t,ht⟩⟩

private theorem path_simultaneous (s : Finset (Test σ)) :
    ∃ a : Completed y, ∀ t ∈ s, a ∈ testPath γ σ hy t := by
  obtain ⟨U,hU⟩ := path_common σ s
  obtain ⟨n,M,p,hm,hc,hp⟩ := Presentations.realize (enough P) x U
  letI := hc
  obtain ⟨K,e⟩ := hm (σ⁻¹).val (σ⁻¹).property.2
  have hx' := (σ⁻¹).property.1
  have hy' : (σ⁻¹).val y.val = y.val := σ.val.injective ((σ.val.apply_symm_apply _).trans hy.symm)
  obtain ⟨q,hq⟩ := e.lift_surjective hy' (K.travel γ (e.lift hx' p))
  obtain ⟨g,hg⟩ := M.permutes_reaches y (u:=M.travel γ p) (v:=q) (PathConnectedSpace.joined _ _)
  let a := Trace.eta _ g
  have he : e.lift hy' (M.turn y a (M.travel γ p)) = K.travel γ (e.lift hx' p) := by
    rw [show M.turn y a = _ from M.turn_eta y g,hg,hq]
  refine ⟨a,fun t ht => ?_⟩
  let d := t.conjugate
  let v := d.lift σ.property.1 t.point
  have hl (w : Loops x) (hw : M.permutes x w p = p) : t.N.permutes x w v = v := by
    have hh := (hp w 1).mp (by simpa using hw)
    have hmem : w ∈ U.toSubgroup := (QuotientGroup.eq_one_iff _).mp (by simpa using hh)
    rw [show t.N.permutes x w = 1 from hU t ht hmem]
    rfl
  obtain ⟨H,hH⟩ := Arrow.exists_of_loop_le p v hl
  let J := H.conjugate e d.symm
  have hn {z : punctured P} (hz : (σ⁻¹).val z.val = z.val) (u : M.layer z) :
      J.layer (e.lift hz u) = d.symm.lift hz (H.layer u) := e.lift_natural hz H d.symm u
  have hh := congrArg J.layer he
  rw [hn,H.natural,H.travel_layer,J.travel_layer,hn,hH,
    show d.symm.lift hx' v = t.point from Subtype.ext (d.symm_map _)] at hh
  change t.N.turn y a (t.N.travel γ v) = d.lift hy (t.M.travel γ t.point)
  apply d.symm.lift_injective hy'
  exact hh.trans (Subtype.ext (d.symm_map _)).symm

theorem exists_path_correction :
    ∃ a : Completed y, ∀ (n : ℕ) (M N : Model P n) (h : M.Conjugate σ.val N) (v : M.layer x),
      N.turn y a (N.travel γ (h.lift σ.property.1 v)) = h.lift hy (M.travel γ v) := by
  let T := testPath γ σ hy
  have hf (s : Finset (Test σ)) : (univ ∩ ⋂ t ∈ s, T t).Nonempty := by
    obtain ⟨g,hg⟩ := path_simultaneous γ σ hy s
    exact ⟨g,mem_univ _,mem_iInter₂.mpr hg⟩
  have hc (t : Test σ) : IsClosed (T t) := isClosed_eq (t.N.continuous_turn y _) continuous_const
  obtain ⟨a,_,ha⟩ := isCompact_univ.inter_iInter_nonempty T hc hf
  exact ⟨a,fun n M N h v => mem_iInter.mp ha ⟨n,M,N,h,v⟩⟩

end Substitution

end
end ZilberPink.RiemannCover
