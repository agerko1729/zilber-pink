import ZilberPink.SpinPermutePersistence
import ZilberPink.SmoothMarkedDescent
import ZilberPink.GenericFibers
import ZilberPink.PairDropField

/-!
# From arithmetic special divisors to arithmeticity in every codimension

The local detection hypothesis uses scalar equations. Each nontrivial
incidence must force a drop from the generic group dimension. Together
they must keep orbit rank at most its value at the center.
-/

namespace ZilberPink.Coordinates.ScalarIncidence

open Set Function Filter
open scoped Topology
noncomputable section

open AffinePrincipal
variable {d : ℕ} {p : PrimeChart.Pol d} (hp : p ≠ 0)

variable {B : ModelObj} {r : ℕ}

def DetectsAt (V : Variation B.M r) (x : B.X) : Prop :=
  ∃ F : Finset (B.X → ℂ), (∀ f ∈ F, B.M.GermAnalytic f x ∧ f x = 0 ∧
    (B.M.Near x (fun y => f y = 0) ∨ B.M.Near x (fun y => f y = 0 → V.dimPointLie y ≠ V.data.g (whole B.X)))) ∧
    B.M.Near x (fun y => (∀ f ∈ F, f y = 0) → V.pointOrbitRank y ≤ V.pointOrbitRank x)

private theorem drop_covered (V : Variation B.M r) {x : B.X} (h : V.dimPointLie x ≠ V.data.g (whole B.X)) :
    x ∈ locus {Y ∈ V.data.special | Y ≠ whole B.X} := by
  obtain ⟨Y,hY,hy,he⟩ := V.exists_special_above B.smooth.1 (point x)
  obtain ⟨z,hz,hg⟩ := (V.group_isGreatest (point x)).1
  change z = x at hz
  subst z
  exact mem_iUnion₂.mpr ⟨Y,⟨hY,fun e => h (hg.trans (he.symm.trans (congrArg V.data.g e)))⟩,hy (mem_singleton x)⟩

variable (V : Variation (obj p hp).M r)
    (hd : ∀ Y ∈ V.data.special, sdim Y + 1 = d → Chow.DefinedOverAlgebraics (obj p hp).M.chow (Y : Set (obj p hp).X))

include hd

theorem rank_near {x : (obj p hp).X} (h : DetectsAt (B:=obj p hp) V x) :
    (obj p hp).M.Near x (fun y => y ∈ (obj p hp).M.arithmeticClosure {x} → V.pointOrbitRank y ≤ V.pointOrbitRank x) := by
  let B := obj p hp
  obtain ⟨F,hF,he⟩ := h
  let S := {Y ∈ V.data.special | Y ≠ whole B.X}
  have hc : S.Countable := (V.countable_special_smooth B.smooth (V.closedTransported B.smooth)).mono fun _ h => h.1
  have he' : B.M.Near x (fun y => ∀ f ∈ F, y ∈ B.M.arithmeticClosure {x} → f y = 0) := by
    apply (B.M.eventually_point_iff x (fun t => ∀ f ∈ F, B.M.value t ∈ B.M.arithmeticClosure {x} → f (B.M.value t) = 0)).mp
    apply (eventually_all_finset F).mpr
    intro f hf
    apply (B.M.eventually_point_iff x _).mpr
    obtain ⟨ha,hx,hf|hf⟩ := hF f hf
    · exact hf.mono fun _ hz _ => hz
    exact persists hp hc (fun h => h.2 rfl) (fun Y hY => hd Y hY.1) ha hx
      (hf.mono fun y hy h => drop_covered (B:=B) V (hy h))
  exact (he.and he').mono fun _ h hy => h.1 fun f hf => h.2 f hf hy

theorem arithmetic_specials (ha : PrimeChart.ArithmeticProjection.Algebraic p)
    (h : ∀ x, DetectsAt (B:=obj p hp) V x) : V.ArithmeticSpecials (B:=obj p hp) := by
  let B := obj p hp
  let hB := stable p ha hp
  letI := B.M.locallyCompactSpace_points
  apply (Variation.arithmeticSpecials_iff_envelope (B:=B) hB).mpr
  intro Y
  obtain ⟨x,⟨hx,_⟩,he⟩ := B.M.exists_generic_image Y isClosed_empty Y.isIrreducible.nonempty.not_subset_empty
    B.M continuous_id
  have hh : B.M.arithmeticClosure {x} = (hB.envelope Y : Set B.X) := by
    change B.M.arithmeticClosure {x} = B.M.arithmeticClosure (Y : Set B.X)
    rw [image_id] at he
    exact he
  obtain ⟨y,hy,_,hu,_,_,hv,_⟩ := V.exists_max_group_near_smooth B.smooth (hB.le_envelope Y hx)
    (V.covers x) (rank_near hp V hd (h x))
  exact le_antisymm ((hv.ge.trans (hu (hh.symm ▸ hy))).trans ((V.domain_isGreatest Y).2 ⟨x,hx,rfl⟩))
    (V.domain_mono (hB.le_envelope Y))

end
end ZilberPink.Coordinates.ScalarIncidence
