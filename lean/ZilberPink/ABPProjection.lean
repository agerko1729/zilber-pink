import ZilberPink.AAOImage
import ZilberPink.ProjectiveConnected
import ZilberPink.PGAmbientGraph

/-!
# Classical density for algebraic projections

In Segre coordinates, the second projection reads a row of an
affine chart. Contracting the chart prime along that row recovers
every equation of the projected image. Classical density for affine
coordinate projections then applies.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter Segre MvPolynomial
open scoped Topology

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] {n m : ℕ}
    (M : ProjectiveModel X n) (N : ProjectiveModel T m) (Y : Subvariety (M.Product N))

private def rowIndex (i : Fin n) : Fin m ↪ Fin (n*m) :=
  ⟨index i, fun _ _ h => congrArg Prod.snd (finProdFinEquiv.injective h)⟩

private theorem projected_chart_mem {i : Fin n} {j : Fin m}
    (hi : ∃ u ∈ (Y : Set (M.Product N)), (M.segre N).rep u (index i j) ≠ 0)
    {x : T} (hx : x ∈ closure (Product.snd '' (Y : Set (M.Product N)))) (hj : N.rep x j ≠ 0) :
    N.chart j x ∈ PrimeChart.locus (PrimeSpectrum.comap (rename (rowIndex i)).toRingHom
      ((M.segre N).chartPrime (index i j) Y hi)) := by
  intro p hp
  let A := {t : T | N.rep t j ≠ 0 → eval (N.chart j t) p = 0}
  have hA : IsClosed A := N.isClosed_chart_equation j p
  let B := {u : M.Product N | (M.segre N).rep u (index i j) = 0}
  have hB : IsClosed B := isOpen_compl_iff.mp ((M.segre N).isOpen_chartDomain (index i j))
  have hs : (Y : Set (M.Product N)) ⊆ B ∪ Product.snd ⁻¹' A := by
    intro u hu
    by_cases hz : (M.segre N).rep u (index i j) = 0
    · exact Or.inl hz
    right
    intro _
    have he := ((M.segre N).mem_chartPrime _ Y hi (rename (rowIndex i) p)).mp hp u hu hz
    rw [eval_rename] at he
    change eval (row i ((M.segre N).chart (index i j) u)) p = 0 at he
    rw [M.segre_chart_row N ((M.segre_nonzero_iff N).mp hz).1] at he
    exact he
  rcases isPreirreducible_iff_isClosed_union_isClosed.mp Y.isIrreducible.2 _ _ hB
    (hA.preimage (M.regular_snd N).continuous) hs with h | h
  · obtain ⟨u,hu,hz⟩ := hi
    exact (hz (h hu)).elim
  exact closure_minimal (image_subset_iff.mpr h) hA hx hj

theorem snd_mem_classical_closure {x : T} (hx : x ∈ closure (Product.snd '' (Y : Set (M.Product N)))) :
    N.point x ∈ closure (N.point '' (Product.snd '' (Y : Set (M.Product N)))) := by
  obtain ⟨j,hj⟩ := exists_nonzero (N.nonzero x)
  obtain ⟨_,hz,⟨u,hu,rfl⟩⟩ := mem_closure_iff.mp hx _ (N.isOpen_chartDomain j) hj
  obtain ⟨i,hi⟩ := exists_nonzero (M.nonzero u.fst)
  let K := M.segre N
  have hk : ∃ u ∈ (Y : Set (M.Product N)), K.rep u (index i j) ≠ 0 :=
    ⟨u,hu,(M.segre_nonzero_iff N).mpr ⟨hi,hz⟩⟩
  let P := K.chartPrime (index i j) Y hk
  have hp := M.projected_chart_mem N Y hk hx hj
  apply mem_closure_iff.mpr
  intro U ho hU
  have hn := (N.eventually_point_iff x (· ∈ U)).mp (ho.mem_nhds hU)
  obtain ⟨V,hV,hv⟩ := hn.in_chart hj
  obtain ⟨W,hw,how,hxw⟩ := mem_nhds_iff.mp hV
  obtain ⟨w,hwp,hwr⟩ := PrimeChart.coordinate_image_meets P (rowIndex i) W how _ hxw hp
  have hc : Continuous (row i : Vec (n*m) → Vec m) := continuous_pi fun k => continuous_apply (index i k)
  obtain ⟨p,hp',he⟩ := K.exists_affinePiece_equation (index i j) Y hk
  obtain ⟨v,⟨hv',hvn⟩,hvw⟩ := ((PrimeChart.frequently_mem_locus_ne P hwp hp').and_eventually
    ((how.preimage hc).mem_nhds hwr)).exists
  obtain ⟨t,ht,ht',rfl⟩ := he v hv' hvn
  obtain ⟨h₁,h₂⟩ := (M.segre_nonzero_iff N).mp ht'
  change row i ((M.segre N).chart (index i j) t) ∈ W at hvw
  rw [M.segre_chart_row N h₁] at hvw
  exact ⟨_,hv _ h₂ (hw hvw),_,⟨t,ht,rfl⟩,rfl⟩

end ZilberPink.Coordinates.ProjectiveModel
