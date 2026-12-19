import ZilberPink.ZKPlane

/-!
# A finite alphabet on a fixed punctured affine line
-/

namespace ZilberPink.Coordinates.AffineLine

open Set PathCover

variable (P : Finset ℂ) (w : punctured P) (r : ℕ)

theorem finite_alphabet :
    ∃ S : Set (FundamentalGroup (punctured P) w), S.Finite ∧ Submonoid.closure S = ⊤ := by
  rcases P.eq_empty_or_nonempty with he | hn
  · subst P
    haveI := simplyConnected_empty
    haveI : Subsingleton (FundamentalGroup (punctured ∅) w) :=
      inferInstanceAs (Subsingleton (Path.Homotopic.Quotient w w))
    exact ⟨univ, finite_univ, Submonoid.closure_univ⟩
  obtain ⟨t, ht⟩ := punctured_scale P w hn
  obtain ⟨S,hS,_⟩ := ht.short_traces
  exact ⟨_, hS.alphabet_finite, hS.alphabet_generates⟩

end ZilberPink.Coordinates.AffineLine
