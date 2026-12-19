import ZilberPink.SpreadOpen
import ZilberPink.SPRegular

/-!
# A smooth dense open of a subvariety

The embedding is allowed to change projective coordinates.
Further relatively open embeddings can be composed.
-/

namespace ZilberPink.Coordinates

open Set Topology ProjectiveModel Function

noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ}

theorem ProjectiveModel.exists_goodCoordinates (M : ProjectiveModel X n) (Y : Subvariety X) :
    (M.goodCoordinates Y (Order.height Y).toNat ∩ (Y : Set X)).Nonempty := by
  obtain ⟨j,h,hh⟩ := M.exists_chartPrime_height Y
  obtain ⟨d,q,hb,hq,hc⟩ := PrimeChart.exists_chart_coheight (M.chartPrime j Y h)
  let E := {x | M.rep x j ≠ 0 → MvPolynomial.eval (M.chart j x) q = 0}
  have hn : ¬ (Y : Set X) ⊆ E := fun hd => hq ((M.mem_chartPrime j Y h q).mpr hd)
  obtain ⟨x,hx,hx'⟩ := not_subset.mp hn
  have hj : M.rep x j ≠ 0 := fun he => hx' fun h => (h he).elim
  have he : MvPolynomial.eval (M.chart j x) q ≠ 0 := fun h => hx' fun _ => h
  obtain ⟨c⟩ := hc _ (M.affinePiece_subset j Y h ⟨x,hx,hj,rfl⟩) he
  obtain ⟨P⟩ := M.immersedPlot_of_chart hj c
  have hd := M.immersion_dim_le (M.height_lt_top (whole X)) P.lands P.chart
    (P.plot.analytic_chart P.chart.self_of_nhds) P.immersed
  change (d : ℤ) ≤ (Order.height Y).toNat at hd
  have hle := ENat.toNat_le_of_le_coe (hh.trans hb)
  have hdim : (Order.height Y).toNat = d := by omega
  rw [hdim]
  refine ⟨x,⟨j,c.idx,hj,(M.notMem_collisionClosure_iff Y.isClosed.isLocallyClosed x hj).mpr
    ⟨_,c.recover,?_⟩⟩,hx⟩
  rintro t ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ hr hs
  have hr' := hr (M.affinePiece_subset j Y h ⟨_,h₁,h₃,rfl⟩)
  have hs' := hs (M.affinePiece_subset j Y h ⟨_,h₂,h₄,rfl⟩)
  rw [h₅] at hr'
  exact h₆ (M.eq_of_chart_eq h₃ h₄ (hr'.symm.trans hs'))

structure SmoothPiece (A : ModelObj) (Y : Subvariety A.X) where
  B : ModelObj
  val : B.X → A.X
  regular : B.M.RegularInCharts A.M val
  embedding : IsEmbedding val
  U : Set A.X
  isOpen : IsOpen U
  range_val : range val = U ∩ (Y : Set A.X)

namespace SmoothPiece

variable {A : ModelObj} {Y : Subvariety A.X} (P : SmoothPiece A Y)

theorem nonempty : (P.U ∩ (Y : Set A.X)).Nonempty := P.range_val ▸ range_nonempty _

theorem closure_range : closure (range P.val) = (Y : Set A.X) := by
  rw [P.range_val,inter_comm]
  exact (closure_minimal inter_subset_left Y.isClosed).antisymm
    (subset_closure_inter_of_isPreirreducible_of_isOpen Y.isIrreducible.2 P.isOpen
      (inter_comm _ _ ▸ P.nonempty))

theorem locallyClosed : IsLocallyClosed (range P.val) :=
  P.range_val.symm ▸ P.isOpen.isLocallyClosed.inter Y.isClosed.isLocallyClosed

def refineOpen (Q : SmoothPiece P.B (whole P.B.X)) : SmoothPiece A Y := by
  have ho : IsOpen (range Q.val) := by rw [Q.range_val]; exact Q.isOpen.inter isOpen_univ
  let U := (P.embedding.isInducing.isOpen_iff.mp ho).choose
  have h := (P.embedding.isInducing.isOpen_iff.mp ho).choose_spec
  refine ⟨Q.B,P.val ∘ Q.val,P.regular.comp Q.regular,P.embedding.comp Q.embedding,U ∩ P.U,h.1.inter P.isOpen,?_⟩
  rw [range_comp,← h.2,image_preimage_eq_inter_range,P.range_val,inter_assoc]

theorem irreducible_open {U : Set A.X} (ho : IsOpen U) (hn : (U ∩ (Y : Set A.X)).Nonempty) :
    IsIrreducible (U ∩ (Y : Set A.X)) := by
  refine ⟨hn,fun V W hV hW ⟨x,⟨hx,hx'⟩,hx''⟩ ⟨y,⟨hy,hy'⟩,hy''⟩ => ?_⟩
  obtain ⟨t,ht,⟨ht₁,ht₂⟩,_,ht₃⟩ := Y.isIrreducible.2 _ _ (ho.inter hV) (ho.inter hW)
    ⟨x,hx',hx,hx''⟩ ⟨y,hy',hy,hy''⟩
  exact ⟨t,⟨ht₁,ht⟩,ht₂,ht₃⟩

end SmoothPiece

theorem ModelObj.exists_smoothPiece (A : ModelObj) (Y : Subvariety A.X) : Nonempty (SmoothPiece A Y) := by
  let U := A.M.goodCoordinates Y (Order.height Y).toNat
  have ho : IsOpen U := A.M.isOpen_goodCoordinates _ _
  haveI := Subtype.irreducibleSpace (SmoothPiece.irreducible_open ho (A.M.exists_goodCoordinates Y))
  let B : ModelObj := ⟨_,A.n,A.M.onOpenClosed ho Y.isClosed,
    (A.M.smooth_on_goodCoordinates ho inter_subset_left).smooth⟩
  exact ⟨⟨B,Subtype.val,(A.M.sameCoordinates_onOpenClosed ho Y.isClosed).regular,
    IsEmbedding.subtypeVal,U,ho,Subtype.range_val⟩⟩

end
end ZilberPink.Coordinates
