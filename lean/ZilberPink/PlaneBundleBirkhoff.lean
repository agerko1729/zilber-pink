import ZilberPink.PlaneBundleSplit
import ZilberPink.PlaneBundleExistence

/-!
# Birkhoff–Grothendieck in holomorphic frame coordinates

A global frame on the affine line can be chosen to have
diagonal transition powers in a holomorphic basis near infinity.
-/

namespace ZilberPink.Coordinates.PlaneBundle

theorem Atlas.exists_splitting {r : ℕ} (A : Atlas r) : Nonempty A.Splitting :=
  A.exists_frame.some.exists_splitting

end ZilberPink.Coordinates.PlaneBundle
