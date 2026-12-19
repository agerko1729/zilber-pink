import ZilberPink.PeriodFactorOpen

/-!
# Smooth models for the two ends of the finite projection
-/

namespace ZilberPink.Coordinates.CommonProjectionOpen

open Set Segre ProjectiveModel Topology

variable {A B : ModelObj} {Y : Subvariety (A.product B).X} (P : CommonProjectionOpen A B Y)

noncomputable section

def basePiece : SmoothPiece A (whole A.X) := by
  have hn : (P.U ∩ (whole A.X : Set A.X)).Nonempty := P.nonempty.mono fun _ h => ⟨h,mem_univ _⟩
  letI := Subtype.irreducibleSpace (SmoothPiece.irreducible_open P.isOpen hn)
  let K := A.M.onOpenClosed P.isOpen (whole A.X).isClosed
  have hs : K.SmoothOfDim (Order.height (whole A.X)).toNat :=
    A.M.smooth_on_goodCoordinates P.isOpen (fun _ h => ⟨_,_,P.base h.1⟩)
  exact ⟨⟨_,A.n,K,hs.smooth⟩,Subtype.val,(A.M.sameCoordinates_onOpenClosed P.isOpen (whole A.X).isClosed).regular,
    IsEmbedding.subtypeVal,P.U,P.isOpen,Subtype.range_val⟩

theorem baseRange : range P.basePiece.val = P.U :=
  P.basePiece.range_val.trans (inter_univ _)

theorem baseEmbedding : IsEmbedding P.basePiece.regular.onPoints :=
  (A.M.sameCoordinates_onOpenClosed P.isOpen (whole A.X).isClosed).isEmbedding_points

theorem isOpen_preimage : IsOpen (Product.fst ⁻¹' P.U : Set (A.product B).X) :=
  P.isOpen.preimage (A.M.regular_fst B.M).continuous

def sourcePiece : SmoothPiece (A.product B) Y := by
  let K := A.product B
  let U : Set K.X := Product.fst ⁻¹' P.U
  have hn : (U ∩ (Y : Set K.X)).Nonempty := by
    obtain ⟨x,hx⟩ := P.nonempty
    obtain ⟨u,hu,he⟩ := P.in_image hx
    exact ⟨u,show u.fst ∈ P.U from he.symm ▸ hx,hu⟩
  letI := Subtype.irreducibleSpace (SmoothPiece.irreducible_open P.isOpen_preimage hn)
  let N := K.M.onOpenClosed P.isOpen_preimage Y.isClosed
  have hs : N.SmoothOfDim (Order.height Y).toNat := by
    apply K.M.smooth_on_goodCoordinates P.isOpen_preimage
    rw [P.dimension]
    exact fun _ h => ⟨_,_,P.source h⟩
  exact ⟨⟨_,K.n,N,hs.smooth⟩,Subtype.val,(K.M.sameCoordinates_onOpenClosed P.isOpen_preimage Y.isClosed).regular,
    IsEmbedding.subtypeVal,U,P.isOpen_preimage,Subtype.range_val⟩

theorem sourceEmbedding : IsEmbedding P.sourcePiece.regular.onPoints :=
  ((A.product B).M.sameCoordinates_onOpenClosed P.isOpen_preimage Y.isClosed).isEmbedding_points

def left (x : P.sourcePiece.B.X) : A.X := (P.sourcePiece.val x).fst

def right (x : P.sourcePiece.B.X) : B.X := (P.sourcePiece.val x).snd

def toBase (x : P.sourcePiece.B.X) : P.basePiece.B.X := ⟨P.left x,x.property.1,mem_univ _⟩

theorem regular_left : P.sourcePiece.B.M.RegularInCharts A.M P.left :=
  (A.M.regular_fst B.M).comp P.sourcePiece.regular

theorem regular_right : P.sourcePiece.B.M.RegularInCharts B.M P.right :=
  (A.M.regular_snd B.M).comp P.sourcePiece.regular

theorem regular_toBase : P.sourcePiece.B.M.RegularInCharts P.basePiece.B.M P.toBase := P.regular_left

theorem onto : Function.Surjective P.toBase := by
  intro t
  obtain ⟨u,hu,he⟩ := P.in_image t.property.1
  exact ⟨⟨u,show u.fst ∈ P.U from he.symm ▸ t.property.1,hu⟩,Subtype.ext he⟩

theorem range_left : range P.left = P.U := by
  change range (P.basePiece.val ∘ P.toBase) = _
  rw [range_comp,P.onto.range_eq,image_univ,P.baseRange]

theorem dense_right (hp : (A.M.regular_snd B.M).imageClosure Y = whole B.X) : DenseRange P.right := by
  intro x
  have hx : x ∈ ((A.M.regular_snd B.M).imageClosure Y : Set B.X) := hp.symm ▸ mem_univ _
  refine closure_minimal ?_ isClosed_closure hx
  rintro _ ⟨t,ht,rfl⟩
  have he : t ∈ closure (range P.sourcePiece.val) := by rwa [P.sourcePiece.closure_range]
  apply closure_minimal _ (isClosed_closure.preimage (A.M.regular_snd B.M).continuous) he
  rintro _ ⟨s,rfl⟩
  exact subset_closure (mem_range_self s)

theorem finite_toBase (hf : ∀ x, ((Y : Set (A.product B).X) ∩ Product.fst ⁻¹' {x}).Finite)
    (x : P.basePiece.B.X) : (P.toBase ⁻¹' {x}).Finite := by
  refine ((hf (P.basePiece.val x)).preimage P.sourcePiece.embedding.injective.injOn).subset ?_
  intro t ht
  exact ⟨t.property.2,congrArg P.basePiece.val ht⟩

end
end ZilberPink.Coordinates.CommonProjectionOpen
