import ZilberPink.ScottFields
import ZilberPink.InertiaTrace
import ZilberPink.ACGEmbedding

/-!
# Ordinary complex monodromy suffices for the dyadic rigidity test
-/

namespace ZilberPink.Coordinates.Variation

open Trace
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) (x : X)

theorem map_dyadicPi_eta (f : ℚ_[2] →+* ℂ) (a : M.Loops x) :
    (V.dyadicPi x (eta _ a)).map f = V.piMatrices (M.point x) a := by
  rw [dyadicPi,dyadic_eta,← integerPiMatrices_cast]
  ext i j
  exact map_intCast f _

theorem dyadicPi_codim_eta (a : M.Loops x) :
    Scott.codim (V.dyadicPi x (eta _ a)) = Scott.codim (V.piMatrices (M.point x) a) := by
  obtain ⟨f⟩ := padic_complex_embedding 2
  rw [Scott.codim_eq_map f,map_dyadicPi_eta]

theorem dyadicPi_irreducible (h : Scott.Irreducible (V.piMatrices (M.point x))) :
    Scott.Irreducible (V.dyadicPi x) := by
  obtain ⟨f⟩ := padic_complex_embedding 2
  have ht : Scott.Irreducible ((V.dyadicPi x).comp (eta _)) :=
    Scott.irreducible_of_extension f (V.map_dyadicPi_eta x f) h
  exact fun U hU => ht U fun t => hU (eta _ t)

end
end ZilberPink.Coordinates.Variation
