import ZilberPink.ScalarImage
import ZilberPink.NeatTranslateProper

/-!
# Properness and separation by all the modular values
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace ScalarChart

open MvPolynomial
variable {A : ModelObj} (F : ScalarChart A)

open Legendre.NeatMarker
variable (v : Index A → ℂ) [IrreducibleSpace (F.source v)]

def values (u : (F.base v).M.Points) (i : Index A) := mapJ (F.input v u i)

theorem proper_values : IsProperMap (F.values v) :=
  (IsProperMap.pi_map (fun _ : Index A => proper_J)).comp (F.closed_input v).isProperMap

theorem row (hi : Injective v) (i : Fin (A.n+1)) : Injective (fun j => v (i,j)) :=
  fun _ _ h => congrArg Prod.snd (hi h)

theorem injective_values (hi : Injective v) : Injective (F.values v) := by
  intro x y h
  apply (F.embedding_input v).injective
  have he (i : Fin (A.n+1)) : F.t v i ((F.base v).M.value x) = F.t v i ((F.base v).M.value y) :=
    Legendre.NeatMarker.injective (row v hi i) (fun j => (F.input v x (i,j)).property)
      (fun j => (F.input v y (i,j)).property) (fun j => congrFun h (i,j))
  exact funext fun i => Subtype.ext (congrArg (fun t => t+v i) (he i.1))

end ScalarChart
end
end ZilberPink.Coordinates
