import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# A group action on a holomorphic curve germ

The functions represent germs fixing the origin. The identity
and composition laws are only required near the origin.
-/

namespace ZilberPink.ComplexGerms

open Filter
open scoped Topology

structure CurveAction (H : Type) [Group H] where
  act : H → ℂ → ℂ
  fix : ∀ e, act e 0 = 0
  analytic : ∀ e, AnalyticAt ℂ (act e) 0
  one : ∀ᶠ t in 𝓝 (0 : ℂ), act 1 t = t
  mul : ∀ e f, ∀ᶠ t in 𝓝 (0 : ℂ), act (e * f) t = act e (act f t)

end ZilberPink.ComplexGerms
