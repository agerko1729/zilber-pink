import ZilberPink.CMSweepCut
import ZilberPink.CMSweepLegendre
import ZilberPink.CMSweepRestriction
import ZilberPink.AffinePrincipalDimension

/-!
# Reducing arithmetic drops to smaller arithmetic drops

For a fixed varying coordinate, a single variation on a smaller
rational open works for all subvarieties at once.
-/

namespace ZilberPink.Coordinates.CMSweep

open Set Function AffinePrincipal AffinePrincipal.Incidence WeightedVariation
noncomputable section

def Through (k : ℕ) : Prop :=
  ∀ (d : ℕ) (q : RatPol d) (hq : q ≠ 0) (V : WeightedVariation (openObj q hq).M 1) (Y : Subvariety (openObj q hq).X),
    Chow.DefinedOverAlgebraics (openObj q hq).M.chow (Y : Set (openObj q hq).X) →
    ∃ D : Set (openObj q hq).X, IsClosed D ∧ ¬(Y : Set _) ⊆ D ∧ ∀ Z ≤ Y,
      sdim Z ≤ (k:ℤ) → Chow.DefinedOverAlgebraics (openObj q hq).M.chow (Z : Set (openObj q hq).X) →
      V.V.data.e Z < V.V.data.e Y → (Z : Set _) ⊆ D

variable {d n : ℕ} {q : RatPol d} {hq : q ≠ 0} {j : Fin d} (A : Cut q hq j n)

theorem Cut.act (σ : ArithmeticAut) (x : (openObj A.p A.hp).X) :
    A.τ ((stable_open A.p A.hp).act σ x) = (stable_open q hq).act σ (A.τ x) :=
  A.same.act_eq _ _ σ x

theorem Cut.parameter (i : Fin n) (x : (openObj A.p A.hp).X) :
    AffineLine.coord (Amplify.translate A.b A.hb i (A.π x)) = scalar q hq j (A.τ x) + Amplify.shift A.b i := by
  change (back _ (A.π x)).val 0 + (Amplify.shift A.b i : ℂ) = _
  rw [A.coord]

theorem Cut.parameter_act (i : Fin n) (σ : ArithmeticAut) (x : (openObj A.p A.hp).X) :
    AffineLine.coord (Amplify.translate A.b A.hb i (A.π ((stable_open A.p A.hp).act σ x))) =
      σ (AffineLine.coord (Amplify.translate A.b A.hb i (A.π x))) := by
  rw [A.parameter,A.parameter,A.act,scalar_act,map_add,map_intCast]

variable {Z : Subvariety (openObj q hq).X} (hz : ((Z : Set _) ∩ range A.τ).Nonempty)

theorem Cut.varies (h : Varies (scalar q hq j) Z) : Varies A.π (lift A.embedding hz) := by
  obtain ⟨x,hx,y,hy,hn⟩ := lift_varies A.embedding hz h (scalar_closed q hq j)
  exact ⟨x,hx,y,hy,fun he => hn ((A.coord x).symm.trans (by rw [he,A.coord,comp_apply]))⟩

theorem Cut.parameter_varies (i : Fin n) (h : Varies (scalar q hq j) Z) :
    Varies (Amplify.translate A.b A.hb i ∘ A.π) (lift A.embedding hz) := by
  obtain ⟨x,hx,y,hy,hn⟩ := lift_varies A.embedding hz h (scalar_closed q hq j)
  refine ⟨x,hx,y,hy,fun he => ?_⟩
  have hh := congrArg AffineLine.coord he
  simp only [comp_apply,A.parameter] at hh
  exact hn (add_right_cancel hh)

theorem cut_step {k : ℕ} (h : Through k) (V : WeightedVariation (openObj q hq).M 1)
    {Y : Subvariety (openObj q hq).X} (hy : ((Y : Set _) ∩ range A.τ).Nonempty)
    (ha : Chow.DefinedOverAlgebraics (openObj q hq).M.chow (Y : Set _))
    (hv : Varies (scalar q hq j) Y) (hn : V.V.data.a Y < n) :
    ∃ D : Set (openObj q hq).X, IsClosed D ∧ ¬(Y : Set _) ⊆ D ∧ ∀ Z ≤ Y,
      sdim Z ≤ (k:ℤ)+1 → Chow.DefinedOverAlgebraics (openObj q hq).M.chow (Z : Set _) →
      V.V.data.e Z < V.V.data.e Y → Varies (scalar q hq j) Z → (Z : Set _) ⊆ D := by
  let S := openObj A.p A.hp
  let W := pullback A.same.regular V
  let B := lift A.embedding hy
  have hB := lift_arithmetic A.embedding hy (stable_open _ _) (stable_open _ _) A.act ha
  have hf := (A.varies hy hv).full A.regular (dimension _ _).le
  have hr : W.V.data.a B < n := (lift_rank A.embedding hy A.same.regular V.V).trans_lt hn
  obtain ⟨i,U,hu⟩ := exists_translated_detector A.b A.hb A.regular W hf hr
  obtain ⟨D,hd,hd',hsub⟩ := h d _ _ U B hB
  let P (Z : Subvariety (openObj q hq).X) := Z ≤ Y ∧ sdim Z ≤ (k:ℤ)+1 ∧
    Chow.DefinedOverAlgebraics (openObj q hq).M.chow (Z : Set _) ∧ V.V.data.e Z < V.V.data.e Y ∧ Varies (scalar q hq j) Z
  have hh (Z : Subvariety (openObj q hq).X) (hp : P Z) (hz : ((Z : Set _) ∩ range A.τ).Nonempty) :
      (lift A.embedding hz : Set S.X) ⊆ D := by
    obtain ⟨hZY,hk,hZ,ht,hv'⟩ := hp
    let T := lift A.embedding hz
    have hT : T ≤ B := fun _ hz' => hZY hz'
    have hA := lift_arithmetic A.embedding hz (stable_open _ _) (stable_open _ _) A.act hZ
    apply sweep (stable_open _ _) ((Amplify.regular A.b A.hb i).comp A.regular) (A.parameter_act i) hA
      (A.parameter_varies hz i hv') hd
    intro C hC hc ha' he
    have hdC := sdim_strictMono S.smooth.1 hC
    rw [lift_dim A.embedding hz A.same.regular] at hdC
    apply hsub C (hC.le.trans hT) (by omega) ha'
    have hE := letter_zero A.b A.hb A.regular i he
    have hU := hu T hT C hC.le hE hc
    have ht' : W.V.data.e T < W.V.data.e B :=
      (lift_defect A.embedding hz A.same.regular V.V).trans_lt (ht.trans_eq (lift_defect A.embedding hy A.same.regular V.V).symm)
    change U.V.data.e C - U.V.data.e B ≤ W.V.data.e T - W.V.data.e B at hU
    omega
  obtain ⟨E,he,he',hE⟩ := descend_bound A.embedding hy hd hd' hh
  exact ⟨E,he,he',fun Z hZ hk ha' ht hv' => hE Z ⟨hZ,hk,ha',ht,hv'⟩⟩

end
end ZilberPink.Coordinates.CMSweep
