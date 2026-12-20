import ZilberPink.SpinArithFrame
import ZilberPink.SpinFieldLocal

/-!
# Gluing the canonical block corrections on an arithmetic base
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Module Matrix Coordinates Set Function Filter
open scoped Topology
noncomputable section

open AffineLine
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}
    {z : Space P} (D : V.MonodromySplit (smooth P) z) (J : LieIdeal ℂ (D.movingLie ℂ))

open scoped Matrix.Norms.Frobenius
open PlaneVariation Infinitesimal
variable {δ : ArithmeticDerivation} {i : Space P} {x : ℂ}

namespace ArithFrame

variable {D} (E : ArithFrame D)

variable {ι : Type} [Fintype ι] (K : Blocks D.moving.variation ι)
    (hK : ∀ j, ∃ J, IsAtom J ∧ Supported D J (K.part j))

include hK in
theorem global (δ : ArithmeticDerivation) :
    ∃ B, Horizontal P (E.U none) (E.U none) B ∧ ∀ t ∉ P, ∀ G, K.Canonical E.C δ G t →
      (∀ᶠ u in 𝓝 t, SolvesAt (E.U none) (arithVel δ (E.U none)) G u) → B t = setTrace 0 (G t) := by
  have he (t : ℂ) (ht : t ∉ P) : ∀ᶠ u in 𝓝[≠] t, ∃ G, K.Canonical E.C δ G u ∧
      ∀ᶠ v in 𝓝 u, SolvesAt (E.U none) (arithVel δ (E.U none)) G v := by
    let i := AffineLine.of t ht
    have hv : ∀ᶠ u in 𝓝[≠] t, ∀ j, ∃ v, (K.part j).Live D.moving.variation i v u := by
      refine eventually_all.mpr fun j => ?_
      obtain ⟨J,hJ,hL⟩ := hK j
      exact live_near D J (K.part j) hJ hL.image hL.kills i (hL.form i)
    filter_upwards [hv,(E.site i).eventually_nhds.filter_mono nhdsWithin_le_nhds] with u hu hf
    exact exists_canonical D K hK E.C (E.regular none) (fun j => E.regular (some j)) E.bracket hf hu δ
  have hb (t : ℂ) (ht : t ∉ P) : HasDerivAt (fun _ : ℂ => (0:ℂ)) (arithVel δ (E.U none) t).trace t := by
    rw [E.vel δ none ht,trace_zero]
    exact hasDerivAt_const _ _
  obtain ⟨T,hT,hG⟩ := PointField.glue (K.Canonical E.C δ) (fun _ _ _ h => h.near) he
    (fun _ ht _ _ h k hf hg => ⟨0,by rw [h.unique k ht hf hg,sub_self,zero_smul]⟩)
    (fun _ ht => E.C.analytic_connection ht) (fun _ ht => arithVel_analytic δ (E.regular none) ht) hb
  refine ⟨T,fun t ht => ?_,hG⟩
  simpa only [SolvesAt,E.vel δ none ht,add_zero] using hT t ht

end ArithFrame

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
