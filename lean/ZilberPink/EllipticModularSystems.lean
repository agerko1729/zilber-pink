import ZilberPink.EllipticModularCharts
import ZilberPink.EllipticFactorTuple

/-!
# An integral modular presentation of elliptic variations

The pointwise identifications respect all pure Hodge pieces,
including when the two columns have been put in opposite order.
-/

namespace ZilberPink.Coordinates.Variation

open UpperCharts Set Legendre.Factors
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} {V : Variation M 2}

def IsElliptic.weighted (h : V.IsElliptic) : WeightedVariation M 1 := ⟨2,V,h.1⟩

variable [IrreducibleSpace X]

theorem IsElliptic.exists_charts (h : V.IsElliptic) (hm : M.Smooth) :
    ∃ U : UpperCharts M, ∀ x, ∃ e : RationalChange 2, e.integral ∧
      ∀ p, e.l.mulVec '' piece V.label (V.H x x) p = piece UpperCharts.label (splitting (U.value x x)) p := by
  obtain ⟨z⟩ := (inferInstance : Nonempty X)
  obtain ⟨s,hs⟩ := h.2
  obtain ⟨D,hD,hp⟩ := exists_positive_lattice V h.1 z
  let W := D.variation hm
  have hq (i : X) : W.Q i = D.e.pushPairing D.Q := rfl
  let U := fromOriented W h.1 s hs hq hp
  refine ⟨U,fun x => ⟨D.marking x,?_,?_⟩⟩
  · obtain ⟨γ,hγ⟩ := V.exists_referenceTransport z x
    unfold ReferenceLattice.marking
    rw [← hγ]
    exact RationalChange.integral_comp hD (V.transportChange_integral γ)
  intro p
  calc
    _ = piece W.label (W.H x x) p := (columnSpace_mul ..).symm
    _ = _ := fromOriented_pieces W h.1 s hs hq hp (W.covers x) p

theorem IsElliptic.exists_decomposition (h : V.IsElliptic) (hm : M.Smooth) :
    ∃ U : UpperCharts M, ∀ x, Nonempty (Decomposition V.label (V.H x x) (fun _ : Unit => U.value x x)) := by
  obtain ⟨U,hU⟩ := h.exists_charts hm
  refine ⟨U,fun x => ?_⟩
  obtain ⟨e,_,he⟩ := hU x
  exact ⟨ellipticFactor e (V.polarized x x (V.covers x)).basis (U.pos x x (U.covers x)) he⟩

end
end ZilberPink.Coordinates.Variation

namespace ZilberPink.Legendre.Factors

open Set Coordinates
noncomputable section

variable {X : Type} [TopologicalSpace X] {n k : ℕ} {M : ProjectiveModel X n}
    {V : Fin k → Variation M 2} (h : ∀ i, (V i).IsElliptic)

def ellipticSum : WeightedVariation M 1 := joint (fun i => (h i).weighted)

variable [IrreducibleSpace X]

theorem ellipticSum_presentation (hm : M.Smooth) :
    ∃ U : Fin k → UpperCharts M, ∀ x,
      (ellipticSum h).V.pointOrbitRank x = (classes (fun i => (U i).value x x)).ncard := by
  choose U hU using fun i => (h i).exists_decomposition hm
  refine ⟨U,fun x => ?_⟩
  let P := tuple x (fun i => (h i).weighted) (fun i (_ : Unit) => (U i).value x x)
    (fun i => Classical.choice (hU i x))
  let Q : Decomposition (ellipticSum h).V.label ((ellipticSum h).V.H x x) (fun i => (U i).value x x) :=
    P.reindex (fun i => (i,())) (fun ⟨i,_⟩ => ⟨i,rfl⟩) (fun _ => rfl)
  exact Q.pointOrbitRank (ellipticSum h).weight

theorem ellipticSum_domain_le (hm : M.Smooth) (Y : Subvariety X) :
    (ellipticSum h).V.data.a Y ≤ k := by
  obtain ⟨U,hU⟩ := ellipticSum_presentation h hm
  obtain ⟨x,_,he⟩ := ((ellipticSum h).V.domain_isGreatest Y).1
  rw [← he,hU]
  have hl : (classes (fun i => (U i).value x x)).ncard ≤ Nat.card (Fin k) :=
    (ncard_image_le (toFinite _)).trans (ncard_le_card _)
  exact_mod_cast (show (classes (fun i => (U i).value x x)).ncard ≤ k by simpa using hl)

end
end ZilberPink.Legendre.Factors
