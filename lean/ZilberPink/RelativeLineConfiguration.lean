import ZilberPink.RelativeLineSpread
import ZilberPink.ArithmeticLine
import ZilberPink.BFGraph
import ZilberPink.SmoothPiece

/-!
# Spreading a regular map with an ordered configuration

Adjoin the coordinates of the configuration before extending
the map. Removing the pairwise diagonals on the target
ensures that the marked coordinates remain distinct on the
whole total space.
-/

namespace ZilberPink.Coordinates.RelativeLine

open Set Function ProjectiveModel
noncomputable section

abbrev line : ModelObj := ⟨AffineLine.Space ∅,2,AffineLine.model ∅,AffineLine.smooth ∅⟩

structure Map {A B : ModelObj} (ha : A.M.StableOverAlgebraics) (hb : B.M.StableOverAlgebraics) where
  f : A.X → B.X
  regular : A.M.RegularInCharts B.M f
  equivariant : ∀ σ x, f (ha.act σ x) = hb.act σ (f x)

variable {A B C : ModelObj} {ha : A.M.StableOverAlgebraics} {hb : B.M.StableOverAlgebraics}
  {hc : C.M.StableOverAlgebraics} {k : ℕ}

def Map.comp (g : Map hb hc) (f : Map ha hb) : Map ha hc :=
  ⟨g.f ∘ f.f,g.regular.comp f.regular,fun σ x => (congrArg g.f (f.equivariant σ x)).trans
    (g.equivariant σ (f.f x))⟩

abbrev Site (ha : A.M.StableOverAlgebraics) := Map (B := line) ha AffineLine.stable

private def distinct (B : ModelObj) (k : ℕ) : Set (B.power line k).X :=
  {x | Injective (fun j => B.slot line k j x)}

private theorem open_distinct : IsOpen (distinct B k) := by
  have he : distinct B k = ⋂ (i : Fin k) (j : Fin k) (_ : i ≠ j),
      {x | B.slot line k i x ≠ B.slot line k j x} := by
    ext x
    simp only [distinct,mem_setOf_eq,mem_iInter]
    exact ⟨fun h i j hn he => hn (h he),fun h i j he => by_contra fun hn => h i j hn he⟩
  rw [he]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite
    fun _ => ((B.slot_regular line k i).isClosed_equalizer (B.slot_regular line k j)).isOpen_compl

private def model (hn : (distinct B k).Nonempty) : ModelObj := by
  let D := B.power line k
  have he : distinct B k ∩ (whole D.X : Set D.X) = distinct B k := inter_univ _
  haveI := Subtype.irreducibleSpace (show IsIrreducible (distinct B k) from
    he ▸ SmoothPiece.irreducible_open open_distinct (he.symm ▸ hn))
  exact ⟨_,D.n,D.M.restrictOpen open_distinct,D.M.smooth_restrictOpen open_distinct D.smooth⟩

private theorem stable (hb : B.M.StableOverAlgebraics) (hn : (distinct B k).Nonempty) :
    (model hn).M.StableOverAlgebraics := by
  intro σ x
  let h := B.power_stable line hb AffineLine.stable k
  obtain ⟨c,hc,he⟩ := h.act_spec σ x.val
  refine ⟨⟨h.act σ x.val,?_⟩,c,hc,he⟩
  intro i j hij
  apply x.property
  apply (AffineLine.stable.act σ).injective
  exact (B.slot_act line hb AffineLine.stable k σ i x.val).symm.trans
    (hij.trans (B.slot_act line hb AffineLine.stable k σ j x.val))

theorem exists_spread (hb : B.M.StableOverAlgebraics) {f : A.X → B.X} (hf : A.M.RegularInCharts B.M f)
    (v : Fin k → A.X → line.X) (hr : ∀ j, A.M.RegularInCharts line.M (v j))
    (hi : ∀ x, Injective (fun j => v j x)) (z : A.X) :
    ∃ (E : PointedSpread A z) (g : Map E.stableS hb) (u : Fin k → Site E.stableS),
      E.fiberLoops.range = E.baseLoops.ker ∧ (∀ x, g.f (E.i x) = f x) ∧
      (∀ i x, (u i).f (E.i x) = v i x) ∧ ∀ t, Injective (fun i => (u i).f t) := by
  let D := B.power line k
  let a := A.powerMap B line f v
  have hv (x : A.X) : a x ∈ distinct B k := by
    simpa only [distinct,mem_setOf_eq,a,ModelObj.slot_powerMap] using hi x
  have hn : (distinct B k).Nonempty := ⟨a z,hv z⟩
  let m : A.X → (model hn).X := fun x => ⟨a x,hv x⟩
  have hm : A.M.RegularInCharts (model hn).M m := A.regular_powerMap B line hf hr
  obtain ⟨E,g,he,hg,hf',ha'⟩ := A.exists_equivariant_spread_map (model hn) hm (stable hb hn) z
  let hD := B.power_stable line hb AffineLine.stable k
  have hval : (model hn).M.SameCoordinates D.M Subtype.val := D.M.sameCoordinates_restrictOpen open_distinct
  let G : Map E.stableS hD := ⟨Subtype.val ∘ g,hval.regular.comp hg,fun σ y =>
    (congrArg Subtype.val (ha' σ y)).trans (hval.act_eq (stable hb hn) hD σ (g y))⟩
  let b : Map hD hb := ⟨_,B.param_regular line k,B.param_act line hb AffineLine.stable k⟩
  let c (j : Fin k) : Site hD :=
    ⟨_,B.slot_regular line k j,fun σ => B.slot_act line hb AffineLine.stable k σ j⟩
  have hG (x : A.X) : G.f (E.i x) = a x := congrArg Subtype.val (congrFun hf' x)
  exact ⟨E,b.comp G,fun j => (c j).comp G,he,fun x =>
    (congrArg b.f (hG x)).trans (A.param_powerMap B line f v x),fun j x =>
    (congrArg (c j).f (hG x)).trans (A.slot_powerMap B line f v j x),fun y => (g y).property⟩

end
end ZilberPink.Coordinates.RelativeLine
