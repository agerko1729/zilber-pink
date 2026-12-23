import ZilberPink.RationalPointSystem
import ZilberPink.RecordPolynomial
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import ZilberPink.RationalPointReduction

/-!
# Transcendental exceptional points on rational affine lines with closed period embeddings
-/

/-!
## Arithmetic polynomials cannot vanish at a transcendental coordinate
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace AffinePrincipal.Incidence

open PrimeChart MvPolynomial
variable {d n : ℕ}

theorem value_injective {u : Vec d} (h : AlgebraicIndependent ℚ u) : Injective (value u) := by
  have he : value u = (aeval u : RatPol d →ₐ[ℚ] ℂ).toRingHom := by
    ext i <;> simp [value,rationalMap]
  rw [he]
  exact algebraicIndependent_iff_injective_aeval.mp h

def arithmeticGeneric (u : Vec d) : Prop :=
  ∀ p : Pol d, p ≠ 0 → ArithmeticProjection.Algebraic p → eval u p ≠ 0

theorem arithmeticGeneric_of_independent {u : Vec d} (h : AlgebraicIndependent ℚ u) :
    arithmeticGeneric u := by
  intro p hp ha he
  obtain ⟨q,hq,g,hg⟩ := rational_multiple p hp ha
  have hn : value u q = 0 := by
    change eval u (rationalMap d q) = 0
    rw [hg,map_mul,he,zero_mul]
  exact hq (value_injective h (hn.trans (map_zero _).symm))

theorem arithmeticGeneric_line {w : ℂ} (hw : Transcendental ℚ w) :
    arithmeticGeneric (fun _ : Fin 1 => w) :=
  arithmeticGeneric_of_independent ((algebraicIndependent_singleton_iff (0 : Fin 1)).mpr hw)

end AffinePrincipal.Incidence
end
end ZilberPink.Coordinates

/-!
## Every strict point drop on an embedded line gives a maximal atypical singleton
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open AffinePrincipal AffinePrincipal.Incidence

namespace EmbeddedSystem

variable (E : EmbeddedSystem)

theorem maximal_optimal : E.maximalPoints ⊆ E.optimalPoints := by
  rw [E.maximalPoints_eq]
  rintro x ⟨hd,h⟩
  refine ⟨mem_univ _,fun Z _ hlt => lt_of_not_ge fun he => ?_⟩
  exact hlt.ne' (h Z (hlt.le rfl) (he.trans_lt hd))

theorem maximal_of_one (hd : E.d = 1) {x : E.B.X}
    (h : 2 ≤ E.V.data.a (whole E.B.X) - E.V.pointOrbitRank x) : x ∈ E.maximalPoints := by
  have he : sdim (whole E.B.X) = 1 := (dimension E.p E.hp).trans (by rw [hd]; rfl)
  rw [E.maximalPoints_eq]
  refine ⟨?_,fun Y hx ha => ?_⟩
  · rw [E.V.source_defect_point,Variation.source_defect_sdim,he]
    change E.V.pointOrbitRank x < E.V.data.a (whole E.B.X) - 1
    omega
  have hp : point x ≤ Y := singleton_subset_iff.mpr hx
  by_contra hn
  have hy := sdim_strictMono E.B.smooth.1 (lt_of_le_of_ne hp (Ne.symm hn))
  have hn' : Y ≠ whole E.B.X := fun hh => by rw [hh] at ha; exact lt_irrefl _ ha
  have ht := sdim_strictMono E.B.smooth.1 (lt_of_le_of_ne (le_whole Y) hn')
  rw [E.B.point_dim] at hy
  rw [he] at ht
  omega

end EmbeddedSystem
end
end ZilberPink.Coordinates

/-! ## An embedded example -/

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
