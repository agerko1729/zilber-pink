import ZilberPink.OBSystem

/-!
# Polynomial identities defining the horizontal and tensor conditions
-/

namespace ZilberPink.OrbitDescent.Spread.System

variable {I J V L K : Type} [AddCommGroup V] [Module ℂ V]
    {Y : (I → ℂ) → System V L K}

structure PolynomialSystem (Y : (I → ℂ) → System V L K) : Prop where
  unary : ∀ i, PolynomialFamily (fun x => (Y x).unary i)
  binary : ∀ i, PolynomialFamily (fun x => (Y x).binary i)

theorem PolynomialSystem.equations (hy : PolynomialSystem Y) (X : System V L K) (u : I → J)
    {f g : (J → ℂ) → V →ₗ[ℂ] V} (hf : PolynomialFamily f) (hg : PolynomialFamily g) :
    Equational (fun x => Compatible X (Y (x ∘ u)) (f x) (g x)) := by
  refine Equational.and (Equational.all fun v => ?_) (Equational.and (Equational.all fun v => ?_)
    (Equational.and (Equational.all fun i => Equational.all fun v => ?_)
      (Equational.all fun i => Equational.all fun v => Equational.all fun w => ?_)))
  · exact Equational.eq (hg.apply (hf.apply (.fixed v))) (.fixed v)
  · exact Equational.eq (hf.apply (hg.apply (.fixed v))) (.fixed v)
  · exact Equational.eq (hf.apply (.fixed (X.unary i v)))
      (((hy.unary i).rename u).apply (hf.apply (.fixed v)))
  · exact Equational.eq (hf.apply (.fixed (X.binary i v w)))
      ((((hy.binary i).rename u).apply (hf.apply (.fixed v))).apply (hf.apply (.fixed w)))

variable (G : Subalgebra ℂ (Module.End ℂ V))

theorem PolynomialSystem.gauges (hy : PolynomialSystem Y) (X : System V L K) (u : I → J)
    {F : (J → ℂ) → G × G} (hp : PolynomialFamily F) :
    Equational (fun x => Compatible X (Y (x ∘ u)) (F x).1.val (F x).2.val) := by
  let f : G × G →ₗ[ℂ] Module.End ℂ V := G.val.toLinearMap.comp (LinearMap.fst ℂ G G)
  let g : G × G →ₗ[ℂ] Module.End ℂ V := G.val.toLinearMap.comp (LinearMap.snd ℂ G G)
  exact hy.equations X u (hp.linear f) (hp.linear g)

end ZilberPink.OrbitDescent.Spread.System
