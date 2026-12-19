import ZilberPink.SpreadExact

/-!
# Keeping an auxiliary parameter in a new spread

An invariant open condition on the auxiliary parameter and
the coordinates can be imposed throughout the spread
provided it holds on the original fiber.
-/

namespace ZilberPink.Coordinates.Spread

open Set Function Topology ProjectiveModel
noncomputable section

variable {A : ModelObj} {z : A.X}

structure AmbientOpen (A : ModelObj) where
  P : Parameter
  U : Set (P.D.product A.ambient).X
  isOpen : IsOpen U
  invariant : ∀ σ, MapsTo ((P.D.M.stableOverAlgebraics_segre A.ambient.M P.stable A.ambient_stable).act σ) U U
  contains : ∀ x, Product.mk P.b (A.intoAmbient x) ∈ U

namespace AmbientOpen

variable (G : AmbientOpen A)

abbrev B := G.P.D.product A.ambient

def incl (x : A.X) : G.B.X := ⟨G.P.b,A.intoAmbient x⟩

theorem regular : A.M.RegularInCharts G.B.M G.incl :=
  (A.M.regular_const G.P.D.M G.P.b).segreMk A.regular_intoAmbient

abbrev region := G.B.M.value ⁻¹' G.U

def embed : C(A.M.Points,G.region) :=
  ⟨fun x => ⟨G.regular.onPoints x,G.contains (A.M.value x)⟩,G.regular.onPoints.continuous.subtype_mk _⟩

end AmbientOpen

namespace Data

variable (D : Data A z) (G : AmbientOpen A)

abbrev additional := (D.P.product G.P).D.product A.ambient

def original (u : (D.additional G).X) : D.B.X := ⟨u.fst.fst,u.snd⟩

def auxiliary (u : (D.additional G).X) : G.B.X := ⟨u.fst.snd,u.snd⟩

theorem original_regular : (D.additional G).M.RegularInCharts D.B.M (D.original G) :=
  ((D.P.D.M.regular_fst G.P.D.M).comp ((D.P.product G.P).D.M.regular_fst A.ambient.M)).segreMk
    ((D.P.product G.P).D.M.regular_snd A.ambient.M)

theorem auxiliary_regular : (D.additional G).M.RegularInCharts G.B.M (D.auxiliary G) :=
  ((D.P.D.M.regular_snd G.P.D.M).comp ((D.P.product G.P).D.M.regular_fst A.ambient.M)).segreMk
    ((D.P.product G.P).D.M.regular_snd A.ambient.M)

theorem additional_stable : (D.additional G).M.StableOverAlgebraics :=
  (D.P.product G.P).D.M.stableOverAlgebraics_segre A.ambient.M (D.P.product G.P).stable A.ambient_stable

theorem additional_act (σ : ArithmeticAut) (u : (D.additional G).X) :
    (D.additional_stable G).act σ u =
      ⟨⟨D.P.stable.act σ u.fst.fst,G.P.stable.act σ u.fst.snd⟩,A.ambient_stable.act σ u.snd⟩ := by
  exact ((D.P.product G.P).D.M.act_segre A.ambient.M (D.P.product G.P).stable A.ambient_stable σ u).trans
    (Product.ext (D.P.D.M.act_segre G.P.D.M D.P.stable G.P.stable σ u.fst) rfl)

theorem original_act (σ : ArithmeticAut) (u : (D.additional G).X) :
    D.original G ((D.additional_stable G).act σ u) = D.stable.act σ (D.original G u) :=
  (congrArg (D.original G) (D.additional_act G σ u)).trans
    (D.P.D.M.act_segre A.ambient.M D.P.stable A.ambient_stable σ (D.original G u)).symm

theorem auxiliary_act (σ : ArithmeticAut) (u : (D.additional G).X) :
    D.auxiliary G ((D.additional_stable G).act σ u) =
      (G.P.D.M.stableOverAlgebraics_segre A.ambient.M G.P.stable A.ambient_stable).act σ (D.auxiliary G u) :=
  (congrArg (D.auxiliary G) (D.additional_act G σ u)).trans
    (G.P.D.M.act_segre A.ambient.M G.P.stable A.ambient_stable σ (D.auxiliary G u)).symm

def attach : Data A z where
  P := D.P.product G.P
  mark := D.mark ∘ Product.fst
  regular := D.regular.comp (D.P.D.M.regular_fst G.P.D.M)
  equivariant σ u := (congrArg (D.mark ∘ Product.fst)
    (D.P.D.M.act_segre G.P.D.M D.P.stable G.P.stable σ u)).trans (D.equivariant σ u.fst)
  center := D.center
  H := D.original G ⁻¹' D.H
  U := D.original G ⁻¹' D.U ∩ D.auxiliary G ⁻¹' G.U
  closedH := D.closedH.preimage (D.original_regular G).continuous
  openU := (D.openU.preimage (D.original_regular G).continuous).inter (G.isOpen.preimage (D.auxiliary_regular G).continuous)
  stableH σ u hu := by
    change D.original G ((D.additional_stable G).act σ u) ∈ D.H
    rw [D.original_act]
    exact D.stableH σ hu
  stableU σ u hu := by
    change D.original G ((D.additional_stable G).act σ u) ∈ D.U ∧
      D.auxiliary G ((D.additional_stable G).act σ u) ∈ G.U
    rw [D.original_act,D.auxiliary_act]
    exact ⟨D.stableU σ hu.1,G.invariant σ hu.2⟩
  fiber t := by
    constructor
    · exact fun h => (D.fiber t).mp ⟨h.1.1,h.2⟩
    rintro ⟨x,rfl⟩
    obtain ⟨hu,hv⟩ := (D.fiber _).mpr (mem_range_self x)
    exact ⟨⟨hu,G.contains x⟩,hv⟩
  pairs j q := D.P.product_codes_left G.P (D.pairs j q)

def toOpen : C((D.attach G).S.obj.M.Points,G.region) where
  toFun x := ⟨((D.auxiliary_regular G).comp (D.attach G).S.regular).onPoints x,
    ((D.attach G).S.obj.M.value x).property.1.1.1.2⟩
  continuous_toFun := ((D.auxiliary_regular G).comp (D.attach G).S.regular).onPoints.continuous.subtype_mk _

theorem toOpen_comp : (D.toOpen G).comp (D.attach G).incl_regular.onPoints = G.embed := rfl

end Data

theorem AmbientOpen.exists_faithful (G : AmbientOpen A)
    (h : Injective (FundamentalGroup.map G.embed (A.M.point z))) :
    ∃ D : PointedSpread A z, D.fiberLoops.range = D.baseLoops.ker ∧ Injective D.fiberLoops := by
  obtain ⟨D⟩ := exists_data A z
  let L := D.attach G
  refine ⟨L.pointed,L.exact_loops,fun a b he => ?_⟩
  apply h
  have ht := congrArg (FundamentalGroup.map (D.toOpen G) (L.S.obj.M.point (L.incl z))) he
  obtain ⟨α,hα⟩ := Path.Homotopic.Quotient.mk_surjective a.toPath
  obtain ⟨β,hβ⟩ := Path.Homotopic.Quotient.mk_surjective b.toPath
  have ha : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk α) = a := hα
  have hb : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk β) = b := hβ
  rw [← ha,← hb] at ht ⊢
  exact ht

end
end ZilberPink.Coordinates.Spread
