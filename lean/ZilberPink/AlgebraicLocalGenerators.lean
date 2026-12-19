import Mathlib.RingTheory.RegularLocalRing.Defs
import ZilberPink.AlgebraicLocalHeight

/-!
# Local generators in the affine coordinate ring
-/

namespace ZilberPink.PrimeChart

open Coordinates MvPolynomial
noncomputable section

variable {n : ℕ}
open Set IsLocalRing

variable (P : Spec n) {x : Vec n} (hx : x ∈ locus P)

@[simp] theorem character_coordMap (u : Pol n) :
    character P hx (coordMap P u) = eval x u :=
  AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp P.asIdeal (aeval x) hx) u

@[simp] theorem character_coords (i : Fin n) : character P hx (coords P i) = x i := by
  rw [coords, Function.comp_apply, character_coordMap, eval_X]

/-- An ambient polynomial representative of a regular function. -/
def liftCoord (v : Coord P) : Pol n := (Ideal.Quotient.mk_surjective v).choose

@[simp] theorem coordMap_liftCoord (v : Coord P) : coordMap P (liftCoord P v) = v :=
  (Ideal.Quotient.mk_surjective v).choose_spec

def readCoord (v : Coord P) (y : Vec n) : ℂ := eval y (liftCoord P v)

theorem analytic_readCoord (v : Coord P) (y : Vec n) : AnalyticAt ℂ (readCoord P v) y :=
  AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) _

theorem readCoord_eq (v : Coord P) : readCoord P v x = character P hx v := by
  rw [readCoord,← character_coordMap P hx,coordMap_liftCoord]

def LocalGenerators {d : ℕ} (g : Fin d → Coord P) : Prop :=
  (∀ i, g i ∈ pointIdeal P hx) ∧
    ∀ v ∈ pointIdeal P hx, ∃ s ∉ pointIdeal P hx, s * v ∈ Ideal.span (range g)

theorem regular_iff_generators {d : ℕ} (hd : ringKrullDim (Local P hx) = d) :
    IsRegularLocalRing (Local P hx) ↔ ∃ g : Fin d → Coord P, LocalGenerators P hx g := by
  classical
  let I := pointIdeal P hx
  let R := Local P hx
  let m := maximalIdeal R
  let f := algebraMap (Coord P) R
  have hm : Ideal.map f I = m := Localization.AtPrime.map_eq_maximalIdeal
  have hf (v : Coord P) : f v ∈ m ↔ v ∈ I := IsLocalization.AtPrime.to_map_mem_maximal_iff R I v
  have hg (J : Ideal (Coord P)) (v : Coord P) :
      f v ∈ J.map f ↔ ∃ s ∉ I, s * v ∈ J :=
    IsLocalization.algebraMap_mem_map_algebraMap_iff I.primeCompl R J v
  constructor
  · intro h
    have hk : m.spanFinrank = d := by
      exact_mod_cast ((isRegularLocalRing_iff R).mp h).trans hd
    obtain ⟨F,hF,hspan⟩ := (IsNoetherian.noetherian m).exists_span_finset_card_eq_spanFinrank
    let e : Fin d ≃ ↥F := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,hF,hk])
    let v : Fin d → R := fun i => (e i).val
    have hv : Ideal.span (range v) = m := by
      have he : range v = (F : Set R) := by
        ext y
        exact ⟨fun ⟨i,h⟩ => h ▸ (e i).property,fun h =>
          ⟨e.symm ⟨y,h⟩,congrArg Subtype.val (e.apply_symm_apply ⟨y,h⟩)⟩⟩
      rwa [he]
    choose s hs using fun i => IsLocalization.surj I.primeCompl (v i)
    let g := fun i => (s i).1
    have he (J : Ideal R) (i : Fin d) : f (g i) ∈ J ↔ v i ∈ J := by
      change algebraMap (Coord P) R (s i).1 ∈ J ↔ _
      rw [← hs i]
      exact J.mul_unit_mem_iff_mem (IsLocalization.map_units R (s i).2)
    refine ⟨g,fun i => (hf _).mp ((he m i).mpr (hv ▸ Ideal.subset_span (mem_range_self i))),?_⟩
    have hl : m ≤ Ideal.map f (Ideal.span (range g)) := by
      rw [← hv,Ideal.span_le]
      rintro _ ⟨i,rfl⟩
      exact (he _ i).mp (Ideal.mem_map_of_mem f (Ideal.subset_span (mem_range_self i)))
    exact fun y hy => (hg _ _).mp (hl ((hf _).mpr hy))
  rintro ⟨g,hi,hl⟩
  have he : m = Ideal.span (range (f ∘ g)) := by
    rw [range_comp,← Ideal.map_span,← hm]
    apply le_antisymm
    · exact Ideal.map_le_iff_le_comap.mpr fun v hv => (hg _ _).mpr (hl v hv)
    · exact Ideal.map_mono (Ideal.span_le.mpr (by rintro _ ⟨i,rfl⟩; exact hi i))
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  change (m.spanFinrank : WithBot ℕ∞) ≤ _
  rw [hd,he]
  have hb := Submodule.spanFinrank_span_le_ncard_of_finite (R := R) (finite_range (f ∘ g))
  have hk : (range (f ∘ g)).ncard ≤ d := by
    simpa using (ncard_image_le (f := f ∘ g) (s := univ))
  exact_mod_cast hb.trans hk

end
end ZilberPink.PrimeChart
