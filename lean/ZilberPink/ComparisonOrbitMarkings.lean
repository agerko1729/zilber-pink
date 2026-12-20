import ZilberPink.ComparisonCostMarking
import ZilberPink.IsogenyHeightMarking

/-!
# Independent integral changes of marking in an elliptic sum

Each summand can have its own integral local system and its own
polarization. A reference polarization can be fixed for their sum.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates UpperCharts CM Factors HodgeSum
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    {I J : Type}

def MarkedBlocks (V : Variation M r) (Q : Matrix (Fin r) (Fin r) ℚ) (x : X) (u : I → ℂ) : Prop :=
  ∃ e : RationalChange r, e.integral ∧
    (∀ v w, pairing Q (e.l.mulVec v) (e.l.mulVec w) = pairing (V.Q x) v w) ∧
    Polarized 1 V.label Q (e.l * V.H x x) ∧
    ∃ P : Decomposition V.label (e.l * V.H x x) u, P.IntegralBlocks Q

variable {V : Variation M r} {W : Variation M s} {Q : Matrix (Fin r) (Fin r) ℚ}
    {R : Matrix (Fin s) (Fin s) ℚ} {u : I → ℂ} {v : J → ℂ} {x : X}

theorem MarkedBlocks.reindex (h : MarkedBlocks V Q x u) (f : J → I)
    (hf : Function.Surjective f) (he : ∀ j, v j = u (f j)) : MarkedBlocks V Q x v := by
  obtain ⟨e,hi,hq,hB,P,hp⟩ := h
  exact ⟨e,hi,hq,hB,P.reindex f hf he,hp.reindex f hf he⟩

theorem MarkedBlocks.directSum (h : MarkedBlocks V Q x u) (g : MarkedBlocks W R x v)
    (hw : V.weight = W.weight) : MarkedBlocks (V.directSum W hw) (block Q R) x (Sum.elim u v) := by
  obtain ⟨e,he,hq,hA,P,hp⟩ := h
  obtain ⟨f,hf,hr,hB,D,hd⟩ := g
  refine ⟨e.blockChange f,RationalChange.blockChange_integral he hf,?_,?_⟩
  · intro y z
    change pairing _ ((block e.l f.l).mulVec y) ((block e.l f.l).mulVec z) = pairing (block _ _) y z
    rw [pairing_block,pairing_block,left_mulVec,left_mulVec,right_mulVec,right_mulVec,hq,hr]
  let T := block e.l f.l * block (V.H x x) (W.H x x)
  change Polarized 1 (Fin.append V.label W.label) _ T ∧
    ∃ L : Decomposition (Fin.append V.label W.label) T _, L.IntegralBlocks _
  unfold T
  rw [block_mul]
  exact ⟨hA.block hB,P.plus D,hp.plus hd⟩

theorem marked_empty {V : Variation M 0} (hw : V.weight = 1) (t : Fin 0 → ℂ) : MarkedBlocks V 0 x t := by
  have he : V.Q x = 0 := Matrix.ext fun i => i.elim0
  refine ⟨1,⟨fun i => i.elim0,fun i => i.elim0⟩,?_,?_,Decomposition.empty _,Decomposition.integralBlocks_empty _ _⟩
  · intro u v
    rw [RationalChange.one_l,Matrix.one_mulVec,Matrix.one_mulVec,he]
  rw [RationalChange.one_l,one_mul,← he,← hw]
  exact V.polarized _ _ (V.covers _)

private theorem paired_blocks {a : Fin 2 → ℤ} {A : Mat 2} {Q : Matrix (Fin 2) (Fin 2) ℚ}
    {z : ℂ} (hz : 0 < z.im) (h : Polarized 1 a Q A)
    (he : ∀ p, piece a A p = piece label (splitting z) p) :
    ∃ P : Decomposition a A (fun _ : Unit => z), P.IntegralBlocks Q := by
  have ha (i j : Fin 2) : Q i j = -Q j i := by simpa using h.parity i j
  have hd (i : Fin 2) : Q i i = 0 := by linarith only [ha i i]
  have ht (x y : Vec 2) : pairing Q x y = (Q 1 0 : ℂ) * pairing form x y := by
    rw [alternating]
    simp only [pairing,Fin.sum_univ_two,hd,ha 0 1,Rat.cast_neg,Rat.cast_zero]
    ring
  let P := ellipticFactor 1 h.basis hz (a:=a) (by
    intro p
    rw [RationalChange.one_l,show (1 : Mat 2).mulVec = id by funext v; exact Matrix.one_mulVec v,Set.image_id,he])
  refine ⟨P,fun g => ⟨modularChange (g ()),modularChange_integral _,?_,?_⟩⟩
  · intro u v
    rw [ht,ht,modularChange_isometry]
  intro i j
  refine Or.inr ⟨(),i,j,fun T _ => ?_⟩
  change _ = (modularChange (g ())).act ((1 : Mat 2)*T*1) i j
  rw [one_mul,mul_one]

variable [IrreducibleSpace X]

theorem elliptic_marked_blocks {V : Variation M 2} (h : V.IsElliptic) (hm : M.Smooth) :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℚ) (U : UpperCharts M),
      ∀ x, MarkedBlocks V Q x (fun _ : Unit => U.value x x) := by
  obtain ⟨z⟩ := (inferInstance : Nonempty X)
  obtain ⟨s,hs⟩ := h.2
  obtain ⟨D,hD,hp⟩ := exists_positive_lattice V h.1 z
  let W := D.variation hm
  have hq (i : X) : W.Q i = D.e.pushPairing D.Q := rfl
  let U := fromOriented W h.1 s hs hq hp
  let Q := D.e.pushPairing (V.Q z)
  refine ⟨Q,U,fun x => ?_⟩
  let e := D.marking x
  obtain ⟨γ,hγ⟩ := V.exists_referenceTransport z x
  have h₀ : e = D.e * V.transportChange γ := by rw [hγ]; rfl
  have hi : e.integral := h₀.symm ▸ RationalChange.integral_comp hD (V.transportChange_integral γ)
  have hie (u v : Vec 2) : pairing Q (e.l.mulVec u) (e.l.mulVec v) = pairing (V.Q x) u v := by
    rw [h₀,RationalChange.mul_l,← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,D.e.pushPairing_isometry]
    exact V.transportChange_isometry γ u v
  have hA : Polarized V.weight V.label Q (e.l * V.H x x) :=
    (V.referenceLattice z D.e D.integral).polarized_marking (V.mem_connectedPatch x)
  rw [h.1] at hA
  exact ⟨e,hi,hie,hA,paired_blocks (U.pos x x (U.covers x)) hA (fromOriented_pieces W h.1 s hs hq hp (W.covers x))⟩

theorem sum_marked_blocks {k : ℕ} {V : Fin k → Variation M 2} (h : ∀ i, (V i).IsElliptic) (hm : M.Smooth) :
    ∃ (Q : Matrix (Fin (ellipticSum h).r) (Fin (ellipticSum h).r) ℚ) (U : Fin k → UpperCharts M),
      ∀ x, MarkedBlocks (ellipticSum h).V Q x (fun i => (U i).value x x) := by
  induction k with
  | zero => exact ⟨0,Fin.elim0,fun _ => marked_empty (ellipticSum h).weight _⟩
  | succ k ih =>
    have ht (i : Fin k) : (V i.succ).IsElliptic := h i.succ
    have he : ellipticSum h = (h 0).weighted.plus (ellipticSum ht) := by
      unfold ellipticSum joint
      rw [List.ofFn_succ]
      rfl
    rw [he]
    obtain ⟨Q,U,hU⟩ := elliptic_marked_blocks (h 0) hm
    obtain ⟨R,L,hL⟩ := ih ht
    refine ⟨block Q R,Fin.cons U L,fun x => ?_⟩
    have hp := (hU x).directSum (hL x) ((h 0).1.trans (ellipticSum ht).weight.symm)
    let f : Fin (k+1) → Unit ⊕ Fin k := Fin.cases (Sum.inl ()) Sum.inr
    have hf : Function.Surjective f := by
      rintro (_ | i)
      · exact ⟨0,rfl⟩
      exact ⟨i.succ,rfl⟩
    apply hp.reindex f hf
    intro i
    induction i using Fin.cases <;> rfl

end
end ZilberPink.Legendre.IsogenyHeight
