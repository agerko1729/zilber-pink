import ZilberPink.OGEqual
import ZilberPink.OGConjugate
import ZilberPink.OPArrows

/-!
# A single comparison for analytic flags and a fixed diagram

The auxiliary list can include summands and graphs of
arrows. The moving list can include every step of every
filtration. The output holds as a germ for each step.
-/

namespace ZilberPink.OrbitDescent.Jet

open Filter
open scoped Topology

noncomputable section

variable {d r : ℕ} {I J : Type} {h : I → ℕ} {ν : J → Type}

abbrev Tags (d : ℕ) (I J : Type) := J ⊕ (I × Directions d × ℕ)

def sizes (ν : J → Type) : Tags d I J → Type
  | .inl j => ν j
  | .inr p => Fin p.2.2

instance [∀ j, Fintype (ν j)] (q : Tags d I J) : Fintype (sizes ν q) := by
  cases q <;> unfold sizes <;> infer_instance

variable (W : ∀ j, Submodule ℂ ((ν j × Fin r) → ℂ)) (B : ∀ i, LocalFrame d r (h i))

def familySpaces : (q : Tags d I J) → Submodule ℂ ((sizes ν q × Fin r) → ℂ)
  | .inl j => W j
  | .inr p => spaceAt (B p.1) p.2.1 p.2.2

theorem exists_germ_map [∀ j, Fintype (ν j)] (hr : PluckerRatios (familySpaces W B))
    (hb : ∀ i, RegularFrame (B i)) (σ : ArithmeticAut) (C : ∀ i, LocalFrame d r (h i))
    (hc : ∀ i, RegularFrame (C i))
    (he : ∀ i (v : Directions d), ConjugateDerivatives σ
      (fun z => B i (z • v.val)) (fun z => C i (z • v.val))) :
    ∃ A : Matrix (Fin r) (Fin r) ℂ, A.det ≠ 0 ∧ MovesSpaces W σ A ∧
      ∀ i, ∀ᶠ x in 𝓝 0, (B i x).mulVecLin.range.map A.mulVecLin = (C i x).mulVecLin.range := by
  obtain ⟨A, ha, hm⟩ := (pluckerRatios_iff_move _).mp hr σ
  refine ⟨A, ha, fun j => hm (.inl j), fun i => equal_of_jets ha (hb i) (hc i) fun v l => ?_⟩
  have ht := (he i v).jet (fun a b => along_analytic ((hb i).entries a b) v.val)
    (fun a b => along_analytic ((hc i).entries a b) v.val)
    (by simpa only [zero_smul] using (hb i).independent)
    (by simpa only [zero_smul] using (hc i).independent) l
  have hh : (spaceAt (B i) v l).map (copyAction (Fin l) A) = spaceAt (C i) v l :=
    SetLike.coe_injective ((hm (.inr (i, v, l))).trans ht.symm)
  exact hh.le

end

end ZilberPink.OrbitDescent.Jet
