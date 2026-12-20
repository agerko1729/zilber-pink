import ZilberPink.MVPullback
import ZilberPink.MultisectionIndex
import ZilberPink.AANLoopChange
import ZilberPink.ABATorus

/-! # Dominant regular pullbacks preserve the full-monodromy condition -/

namespace ZilberPink.Coordinates.Variation

open Function
variable {A B : ModelObj} {r : ℕ} (V : Variation B.M r)
    {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f) (hd : DenseRange f)

include hd

theorem pullback_monodromy_relIndex_of_dense (z : A.X) :
    ((V.pullback hf).monodromyGroup z).relIndex (V.monodromyGroup (f z)) ≠ 0 := by
  let L := (hf.loops z).range
  letI : L.FiniteIndex := hf.finiteIndex_of_denseRange hd (A.M.point z)
  have hl : L.map (V.loopChange (f z)) ≤ (V.pullback hf).monodromyGroup z := by
    rintro _ ⟨_,⟨a,rfl⟩,rfl⟩
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
    change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = a at hγ
    subst a
    exact ⟨γ,V.pullback_transportChange hf γ⟩
  exact mt (Subgroup.relIndex_eq_zero_of_le_left hl) (V.index_loopChange (f z) L)

theorem pullback_monodromy_lie_of_dense (z : A.X) :
    lieSpace ((V.pullback hf).rational_algebraicMonodromy z) = lieSpace (V.rational_algebraicMonodromy (f z)) :=
  SetLike.coe_injective (lie_matrixClosure_eq (V.pullback_monodromyGroup_le hf z)
    (V.pullback_monodromy_relIndex_of_dense hf hd z))

theorem pullback_fullMonodromyLie_iff_of_dense (z : A.X) :
    (V.pullback hf).FullMonodromyLie A.smooth z ↔ V.FullMonodromyLie B.smooth (f z) := by
  unfold FullMonodromyLie
  rw [V.pullback_monodromy_lie_of_dense hf hd z]
  have he : lieSpace ((V.pullback hf).rational_genericGroup A.smooth z) =
      lieSpace (V.rational_genericGroup B.smooth (f z)) := by
    apply SetLike.coe_injective
    change lie ((V.pullback hf).genericGroup z) = lie (V.genericGroup (f z))
    rw [V.pullback_genericGroup hf B.smooth A.smooth hd]
  rw [he]

end ZilberPink.Coordinates.Variation
