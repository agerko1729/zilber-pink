import ZilberPink.BKUFrozenRank
import ZilberPink.RationalPowerInputs
import ZilberPink.HorizontalJetPatches

/-!
# One frozen fiber preserves every arithmetic competition and creates a new optimum
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)

variable {V} {z : B.X} (h : V.FullMonodromyLie B.smooth z)

include h in
/-- The exceptional loci for a countable family of frozen systems
can be avoided simultaneously. In particular the additive formula
holds on every arithmetic subvariety for the same frozen fiber. -/
theorem FullMonodromyLie.exists_generic_freeze :
    ∃ u : B.X, (∀ Y : Subvariety B.X, Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X) →
      (u ∈ (Y : Set B.X) → Y = whole B.X) ∧
        (V.frozenPair u).data.a Y = V.data.a Y + V.data.a (whole B.X)) := by
  let A := {Y : Subvariety B.X | Chow.DefinedOverAlgebraics B.M.chow (Y : Set B.X)}
  have hc : A.Countable := B.countable_arithmetic_inputs
  letI : Countable A := hc.to_subtype
  choose t ht he using fun Y : A => (V.domain_isGreatest Y.val).1
  obtain ⟨u,hu,hmax,hr⟩ := V.exists_simultaneous_max (fun Y : A => V.frozenPair (t Y))
    (A:=A \ {whole B.X}) (hc.mono diff_subset) (fun ha => ha.2 rfl)
  refine ⟨u,fun Y hY => ⟨fun hv => ?_,?_⟩⟩
  · by_contra hn
    exact hu (mem_iUnion₂.mpr ⟨Y,⟨hY,hn⟩,hv⟩)
  let T : A := ⟨Y,hY⟩
  have h₁ := ((V.frozenPair u).domain_isGreatest Y).2 ⟨t T,ht T,rfl⟩
  rw [frozenPair_rank_swap,hr T,frozenPair_orbit _ _ h,he T] at h₁
  let C := V.pullback (B.M.regular_const B.M u)
  have hu' : C.data.a Y = V.data.a (whole B.X) := by
    obtain ⟨y,_,hy⟩ := (C.domain_isGreatest Y).1
    exact hy.symm.trans ((V.pullback_pointOrbitRank _ y).trans hmax)
  have h₂ := C.directSum_domain_le V rfl Y
  rw [hu',add_comm (V.data.a (whole B.X))] at h₂
  exact le_antisymm h₂ h₁

include h in
/-- Arithmetic competitors give exactly the same optima, for every
input. Yet one new proper optimum over the complex numbers contains
the chosen fiber and has no equations over the algebraic numbers. -/
theorem FullMonodromyLie.exists_freeze_optima (ha : sdim (whole B.X) < V.data.a (whole B.X)) :
    ∃ u : B.X, (∀ A, optima (V.frozenPair u).data.e (B.M.arithmeticInside A) =
      optima V.data.e (B.M.arithmeticInside A)) ∧
      ∃ Z ∈ optima (V.frozenPair u).data.e (inside univ), u ∈ (Z : Set B.X) ∧
        Z ≠ whole B.X ∧ ¬ Chow.DefinedOverAlgebraics B.M.chow (Z : Set B.X) := by
  obtain ⟨u,hu⟩ := h.exists_generic_freeze
  obtain ⟨Z,hZ,hm,hn⟩ := h.frozen_optimum ha u
  refine ⟨u,fun A => optima_shift (V.data.a (whole B.X)) ?_,Z,hZ,hm,hn,fun hd => hn ((hu Z hd).1 hm)⟩
  intro Y hY
  change (V.frozenPair u).data.a Y - sdim Y = V.data.a Y - sdim Y + _
  rw [(hu Y hY.2).2]
  omega

include h in
theorem FullMonodromyLie.exists_freeze_not_dropJets (hb : B.M.StableOverAlgebraics)
    (ha : sdim (whole B.X) < V.data.a (whole B.X))
    (hf : (optima V.data.e (B.M.arithmeticInside univ)).Finite) :
    ∃ u : B.X, (optima (V.frozenPair u).data.e (B.M.arithmeticInside univ)).Finite ∧
      ¬ (V.frozenPair u).HasDropJetPatches univ := by
  obtain ⟨u,he,Z,hZ,_,_,hn⟩ := h.exists_freeze_optima ha
  have hf' := (he univ).symm ▸ hf
  refine ⟨u,hf',fun hj => ?_⟩
  rw [hj.optima_eq_arithmetic B.smooth hb B.M.definedOverAlgebraics_univ hf'] at hZ
  exact hn hZ.1.2

end Variation

end
end ZilberPink.Coordinates
