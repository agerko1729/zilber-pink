import ZilberPink.RationalPointLine
import ZilberPink.RationalPointReduction

/-!
# Transcendental exceptional points on rational affine lines with closed period embeddings
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open AffinePrincipal AffinePrincipal.Incidence

theorem exists_embedded_transcendental (w : ℂ) (hw : Transcendental ℚ w) (n : ℕ) :
    ∃ E : EmbeddedSystem, E.d = 1 ∧ E.RationalBase ∧
      ∃ x ∈ E.maximalPoints, x ∈ E.optimalPoints ∧ (∀ i, (back E.p x).val i = w) ∧
        arithmeticGeneric (back E.p x).val ∧ (n : ℤ) ≤ E.V.data.a (whole E.B.X) - E.V.pointOrbitRank x := by
  obtain ⟨A⟩ := Amplifier.exists_for w (n+2)
  let p := rationalMap 1 A.q
  have hp : p ≠ 0 := rationalMap_ne A.hq
  have hg := arithmeticGeneric_line hw
  have hc : (fun _ => w) ∈ region (Markers.cut p) :=
    hg _ (Markers.cut_ne p hp) ((Markers.map_cut A.q) ▸ rationalMap_algebraic (Markers.rationalCut A.q))
  let x := into (Markers.cut p) ⟨_,hc⟩
  have he : Markers.incl p hp x = A.center := Subtype.ext rfl
  let hf := Markers.regular p hp
  let W := WeightedVariation.pullback hf A.W
  obtain ⟨_,F,hF⟩ := Markers.exists_identity_factor p hp W x
  let E : EmbeddedSystem := ⟨1,_,_,Markers.enlarged p hp W,x,F,hF⟩
  have h := sum_increment hf A.W (L:=Markers.family p hp W) List.mem_cons_self
    (Z:=whole (Markers.base p hp).X) (x:=x) (mem_univ _)
  rw [hf.imageClosure_whole (Markers.dense p hp),he] at h
  have hl : (↑(n+2) : ℤ) ≤ E.V.data.a (whole E.B.X) - E.V.pointOrbitRank x := A.drop.trans h
  have hm := E.maximal_of_one rfl (x:=x) (by omega)
  have hx : (back E.p x).val = fun _ => w := congrArg Subtype.val (back_into _ _)
  exact ⟨E,rfl,⟨_,Markers.map_cut A.q⟩,x,hm,E.maximal_optimal hm,congrFun hx,hx.symm ▸ hg,by omega⟩
end
end ZilberPink.Coordinates
