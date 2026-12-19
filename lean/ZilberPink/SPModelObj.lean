import ZilberPink.Base

/-!
# A smooth irreducible projective coordinate model

The base carries its Zariski topology. The model may have
a locally closed image in projective space.
-/

namespace ZilberPink.Coordinates

structure ModelObj where
  X : Type
  [top : TopologicalSpace X]
  [irr : IrreducibleSpace X]
  n : ℕ
  M : ProjectiveModel X n
  smooth : M.Smooth

attribute [instance] ModelObj.top ModelObj.irr

end ZilberPink.Coordinates
