import ZilberPink.EllipticFieldCharts
import ZilberPink.EllipticFieldRank
import ZilberPink.OwnEnvelopeRank

/-!
# Arithmetic special subvarieties for elliptic blocks

The period invariants must commute with automorphisms over
the algebraic numbers. This holds for each nonconstant
elliptic summand over an arithmetic principal open.
-/

namespace ZilberPink.Coordinates.EllipticField

open Set Legendre Factors IsogenyHeight HodgeSum WeightedVariation
noncomputable section
variable {A B : ModelObj}

def Blocks (h : B.M.StableOverAlgebraics) (W : WeightedVariation B.M 1) : Prop :=
  ∃ (I : Type) (_ : Finite I) (U : I → UpperCharts B.M) (Q : Matrix (Fin W.r) (Fin W.r) ℚ),
    (∀ x, MarkedBlocks W.V Q x (fun i => (U i).value x x)) ∧
    ∀ i σ x, (U i).jValue (h.act σ x) = σ ((U i).jValue x)

namespace Blocks

variable {hb : B.M.StableOverAlgebraics} {W V : WeightedVariation B.M 1}

theorem of_elliptic (hB : AlgebraicLines B) {V : Variation B.M 2}
    (hV : V.IsElliptic) (hp : 0 < V.data.p (whole B.X)) : Blocks hb hV.weighted := by
  obtain ⟨Q,U,hU⟩ := elliptic_marked_blocks hV B.smooth
  exact ⟨Unit,inferInstance,fun _ => U,Q,hU,fun _ => invariant_act hb hB U (nonconstant hV.weighted U hU hp)⟩

theorem empty : Blocks hb (WeightedVariation.empty B.M 1) :=
  ⟨Fin 0,inferInstance,Fin.elim0,0,fun _ => marked_empty rfl _,fun i => i.elim0⟩

theorem plus (h : Blocks hb W) (g : Blocks hb V) : Blocks hb (W.plus V) := by
  obtain ⟨I,hI,U,Q,hU,hu⟩ := h
  obtain ⟨J,hJ,T,R,hT,ht⟩ := g
  letI := hI
  letI := hJ
  refine ⟨I ⊕ J,inferInstance,Sum.elim U T,block Q R,fun x => ?_,?_⟩
  · apply ((hU x).directSum (hT x) (W.weight.trans V.weight.symm)).reindex id Function.surjective_id
    rintro (i|j) <;> rfl
  rintro (i|j)
  · exact hu i
  exact ht j

theorem pullback {f : A.X → B.X} (h : Blocks hb W) (ha : A.M.StableOverAlgebraics)
    (hf : A.M.RegularInCharts B.M f) (he : ∀ σ x, f (ha.act σ x) = hb.act σ (f x)) :
    Blocks ha (WeightedVariation.pullback hf W) := by
  obtain ⟨I,hI,U,Q,hU,hu⟩ := h
  refine ⟨I,hI,fun i => (U i).pullback hf,Q,fun x => hU (f x),fun i σ x => ?_⟩
  exact (congrArg (U i).jValue (he σ x)).trans (hu i σ (f x))

theorem rank_act (h : Blocks hb W) (σ : ArithmeticAut) (x : B.X) :
    W.V.pointOrbitRank (hb.act σ x) = W.V.pointOrbitRank x := by
  obtain ⟨I,hI,U,Q,hU,hu⟩ := h
  letI := hI
  have hp (x : B.X) (i : I) := (U i).pos x x ((U i).covers x)
  rw [(hU _).rank W.weight,(hU x).rank W.weight,classes_conjugate σ.toRingEquiv (hp x) (hp _) (fun i => hu i σ x)]

theorem arithmeticSpecials (h : Blocks hb W) : W.V.ArithmeticSpecials :=
  fun _ hY => W.V.special_defined_of_rank_invariant B.smooth hb h.rank_act hY

theorem excess (h : Blocks hb W) (x : B.X) : OwnEnvelope.excess hb W.V x = -sdim (hb.envelope (point x)) :=
  OwnEnvelope.excess_of_arithmetic_specials hb _ h.arithmeticSpecials

theorem power (h : Blocks hb W) (D : ModelObj) (hd : D.M.StableOverAlgebraics) (n : ℕ) :
    Blocks (D.power_stable B hd hb n) (D.joint B W n) := by
  obtain ⟨I,hI,U,Q,hU,hu⟩ := h
  letI := hI
  obtain ⟨R,hR⟩ := marked_power D B U hU n
  refine ⟨Fin n × I,inferInstance,externalCharts D B U n,R,hR,fun i σ x => ?_⟩
  exact (congrArg (U i.2).jValue (D.slot_act B hd hb n σ i.1 x)).trans (hu i.2 σ _)

theorem square_specials (h : Blocks hb W) :
    Variation.ArithmeticSpecials (B:=B.product B) (W.V.productSum W.V rfl) := by
  have ha : (B.product B).M.StableOverAlgebraics := B.M.stableOverAlgebraics_segre B.M hb hb
  have hf := h.pullback ha (B.M.regular_fst B.M)
    (fun σ x => congrArg ProjectiveModel.Product.fst (B.M.act_segre B.M hb hb σ x))
  have hg := h.pullback ha (B.M.regular_snd B.M)
    (fun σ x => congrArg ProjectiveModel.Product.snd (B.M.act_segre B.M hb hb σ x))
  exact (hg.plus hf).arithmeticSpecials

theorem ellipticSum (hB : AlgebraicLines B) {d : ℕ} {V : Fin d → Variation B.M 2}
    (hV : ∀ i, (V i).IsElliptic) (hp : ∀ i, 0 < (V i).data.p (whole B.X)) :
    Blocks hb (Factors.ellipticSum hV) := by
  induction d with
  | zero => exact empty
  | succ d ih =>
    have hr := ih (fun i => hV i.succ) (fun i => hp i.succ)
    unfold Factors.ellipticSum joint
    rw [List.ofFn_succ]
    exact plus (of_elliptic hB (hV 0) (hp 0)) hr

end Blocks
end
end ZilberPink.Coordinates.EllipticField
