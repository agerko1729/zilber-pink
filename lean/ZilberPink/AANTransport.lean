import ZilberPink.AANIndex
import ZilberPink.RTTransport

/-!
# Complex path transport of an integral variation
-/

namespace ZilberPink.Coordinates.Variation

open Arithmetic Path.Homotopic.Quotient

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r)

noncomputable def complexTransport : ComplexTransport M.Points (Vec r) where
  along p := p.lift (fun γ => (V.transportChange γ).flatEquiv)
    (fun _ _ h => congrArg RationalChange.flatEquiv (V.transportChange_homotopic h))
  refl x := by
    apply LinearEquiv.ext
    intro v
    change (V.transportChange (.refl x)).l.mulVec v = v
    rw [V.transportChange_refl_l, Matrix.one_mulVec]
  trans p q := by
    obtain ⟨γ,rfl⟩ := mk_surjective p
    obtain ⟨δ,rfl⟩ := mk_surjective q
    apply LinearEquiv.ext
    intro v
    change (V.transportChange (γ.trans δ)).l.mulVec v =
      (V.transportChange δ).l.mulVec ((V.transportChange γ).l.mulVec v)
    rw [transportChange_trans_mul, RationalChange.mul_l, Matrix.mulVec_mulVec]

theorem complexTransport_loop (z : X) (g : FundamentalGroup M.Points (M.point z)) :
    V.complexTransport.along g.toPath = (V.loopChange z g).flatEquiv := by
  obtain ⟨γ,hγ⟩ := mk_surjective g.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g at hγ
  subst g
  rfl

end ZilberPink.Coordinates.Variation

namespace ZilberPink.Arithmetic.ComplexTransport

variable {X F : Type*} [TopologicalSpace X] [AddCommGroup F] [Module ℂ F]
    (P : ComplexTransport X F) (z : X)

noncomputable def loopEquiv : FundamentalGroup X z →* (F ≃ₗ[ℂ] F) where
  toFun g := P.along g.toPath
  map_one' := P.refl z
  map_mul' g h := P.trans h.toPath g.toPath

def Bracket (b : X → F → F → F) : Prop :=
  ∀ {x y} (γ : Path.Homotopic.Quotient x y) u v, P.along γ (b x u v) = b y (P.along γ u) (P.along γ v)

variable {P} {Q : ComplexTransport X F} {f : X → F ≃ₗ[ℂ] F} {a b : X → F → F → F}

theorem Flat.bracket [PathConnectedSpace X] (hf : P.Flat Q f) (ha : P.Bracket a) (hb : Q.Bracket b)
    (hz : ∀ u v, f z (a z u v) = b z (f z u) (f z v)) (x : X) (u v : F) :
    f x (a x u v) = b x (f x u) (f x v) := by
  let p := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath z x)
  have he (w : F) : f x (P.along p w) = Q.along p (f z w) := DFunLike.congr_fun (hf p) w
  obtain ⟨s,rfl⟩ := (P.along p).surjective u
  obtain ⟨t,rfl⟩ := (P.along p).surjective v
  rw [← ha p,he,he,he,hz,hb p]

end ZilberPink.Arithmetic.ComplexTransport
