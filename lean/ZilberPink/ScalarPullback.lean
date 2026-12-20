import ZilberPink.ScalarParameters
import ZilberPink.RestrictedLevelFinite
import ZilberPink.RestrictedLevelPoints
import ZilberPink.UFImageDimension

/-!
# Keeping dimension, maximal marking and connected level on the smaller open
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

theorem dimension : sdim (whole (F.base v).X) = sdim (whole A.X) := by
  have hi : Injective (F.incl v) := Subtype.val_injective
  have h := (F.regular v).sdim_imageClosure_eq_of_injOn (whole (F.base v).X) hi.injOn
  rw [(F.regular v).imageClosure_whole (F.dense v)] at h
  exact h.symm

variable {r : ℕ} (V : Variation A.M r) (z : (F.base v).X)

theorem maximal (h : V.dimPointLie z.val = V.data.g (whole A.X)) :
    (V.pullback (F.regular v)).genericGroup z = (V.pullback (F.regular v)).markedGroup z z := by
  apply Variation.genericGroup_eq_of_max _ (F.base v).smooth
  have he := (V.pullback_ranks (F.regular v) A.smooth (whole (F.base v).X)).1
  rw [(F.regular v).imageClosure_whole (F.dense v)] at he
  exact h.trans he.symm

theorem mono (hm : V.monodromyGroup z.val ≤ V.connectedPrincipalGroup A.smooth z.val 4) :
    (V.pullback (F.regular v)).monodromyGroup z ≤
      (V.pullback (F.regular v)).connectedPrincipalGroup (F.base v).smooth z 4 := by
  rw [V.pullback_connectedPrincipalGroup 4 (F.regular v) (F.dense v) z]
  exact (V.pullback_monodromyGroup_le (F.regular v) z).trans hm

end ScalarChart
end
end ZilberPink.Coordinates
