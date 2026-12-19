import ZilberPink.SpreadCharts
import ZilberPink.CurveSheet

/-!
# Local projection tests at the two centers of a spread

The parameter is regular in its arithmetic envelope. Points on
the smooth source have suitable tests in the projective ambient
space as well.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter
open scoped Topology

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n d : ℕ}
    {M : ProjectiveModel X n} {N : ProjectiveModel T n}

theorem StableOverAlgebraics.goodCoordinates_of_generic (hM : M.StableOverAlgebraics)
    {Y : Subvariety X} {x : X} (he : M.arithmeticClosure {x} = (Y : Set X)) :
    x ∈ M.goodCoordinates Y (Order.height Y).toNat := by
  have hx := he ▸ M.subset_arithmeticClosure {x} (mem_singleton x)
  obtain ⟨j,hj⟩ := Segre.exists_nonzero (M.nonzero x)
  obtain ⟨k,⟨C⟩⟩ := Specialization.exists_chart (M.chart j x)
  have hg : x ∈ M.goodCoordinates Y k := by
    refine ⟨j,C.idx,hj,(M.notMem_collisionClosure_iff Y.isClosed.isLocallyClosed x hj).mpr
      ⟨_,C.recover,?_⟩⟩
    rintro t ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ hr hs
    have h := hr ((M.mem_arithmeticClosure_iff_chart hj h₃).mp (he.symm ▸ h₁))
    have h' := hs ((M.mem_arithmeticClosure_iff_chart hj h₄).mp (he.symm ▸ h₂))
    rw [h₅] at h
    exact h₆ (M.eq_of_chart_eq h₃ h₄ (h.symm.trans h'))
  obtain ⟨P⟩ := hM.immersedPlot_of_specializationChart he hj C
  have hb := M.plot_rank_le_sdim Y P.plot P.chart.self_of_nhds P.lands
  rw [LinearMap.finrank_range_of_inj P.immersed,Module.finrank_pi,Fintype.card_fin] at hb
  have ht := M.height_le_of_goodCoordinates hx hg
  have heq : k = (Order.height Y).toNat := by unfold sdim at hb; omega
  rwa [heq] at hg

theorem SameCoordinates.goodCoordinates {f : X → T} (hf : M.SameCoordinates N f)
    (hs : M.SmoothOfDim d) (x : X) : f x ∈ N.goodCoordinates (range f) d := by
  obtain ⟨j,hj,q,s,_,_,hn⟩ := hs x
  have hu := (hf.chart_ne_iff x j).mpr hj
  obtain ⟨U,hU,hr⟩ := hn.in_chart hj
  refine ⟨j,q,hu,(N.notMem_collisionClosure_iff hf.isLocallyClosed_range (f x) hu).mpr
    ⟨U,by rwa [hf.chart_eq],?_⟩⟩
  rintro ⟨_,_⟩ ⟨⟨u,rfl⟩,⟨v,rfl⟩,h₁,h₂,he,hne⟩ hu hv
  have hj₁ := (hf.chart_ne_iff u j).mp h₁
  have hj₂ := (hf.chart_ne_iff v j).mp h₂
  change N.chart j (f u) ∈ U at hu
  change N.chart j (f v) ∈ U at hv
  change N.chart j (f u) ∘ q = N.chart j (f v) ∘ q at he
  simp only [hf.chart_eq] at hu hv he
  exact hne (congrArg f (M.eq_of_chart_eq hj₁ hj₂
    ((hr u hj₁ hu).2.symm.trans ((congrArg s he).trans (hr v hj₂ hv).2))))

end ZilberPink.Coordinates.ProjectiveModel
