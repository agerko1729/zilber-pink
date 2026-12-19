import ZilberPink.SpreadLoops

/-!
# Commutative squares on fundamental groups with specified basepoints
-/

namespace ZilberPink.PathCover

open Path.Homotopic.Quotient
noncomputable section

variable {X Y Z W : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [TopologicalSpace W]
  {x : X} {y : Y} {z : Z} {w : W}

theorem based_map_eq (f : C(X,Y)) (a : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq f (show f x = f x from rfl) a = FundamentalGroup.map f x a := by
  obtain ⟨γ,h⟩ := mk_surjective a.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = a at h
  subst a
  rw [FundamentalGroup.mapOfEq_apply]
  rfl

theorem based_square {f : C(X,Y)} {g : C(X,Z)} {u : C(Y,W)} {v : C(Z,W)}
    (hf : f x = y) (hg : g x = z) (hu : u y = w) (hv : v z = w)
    (he : ∀ t, u (f t) = v (g t)) (a : FundamentalGroup X x) :
    FundamentalGroup.mapOfEq u hu (FundamentalGroup.mapOfEq f hf a) =
      FundamentalGroup.mapOfEq v hv (FundamentalGroup.mapOfEq g hg a) := by
  obtain ⟨γ,h⟩ := mk_surjective a.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = a at h
  subst a
  simp only [FundamentalGroup.mapOfEq_apply]
  exact congrArg (fun p : Path w w => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
    (Path.ext (funext fun t => he (γ t)))

private theorem based_inverse {f : C(X,Y)} {g : C(Y,X)} (hf : f x = y) (hg : g y = x)
    (h : Function.LeftInverse g f) :
    Function.LeftInverse (FundamentalGroup.mapOfEq g hg) (FundamentalGroup.mapOfEq f hf) := by
  intro a
  obtain ⟨γ,ha⟩ := mk_surjective a.toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = a at ha
  subst a
  rw [FundamentalGroup.mapOfEq_apply,FundamentalGroup.mapOfEq_apply]
  exact congrArg (fun p : Path x x => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p))
    (Path.ext (funext fun t => h (γ t)))

def basedEquiv (f : X ≃ₜ Y) (hf : f x = y) : FundamentalGroup X x ≃* FundamentalGroup Y y :=
  let g : C(X,Y) := ⟨f,f.continuous⟩
  let h : C(Y,X) := ⟨f.symm,f.symm.continuous⟩
  have hg : g x = y := hf
  have hh : h y = x := hf ▸ f.symm_apply_apply x
  MulEquiv.ofBijective (FundamentalGroup.mapOfEq g hg)
    ⟨(based_inverse hg hh f.symm_apply_apply).injective,(based_inverse hh hg f.apply_symm_apply).surjective⟩

theorem based_finiteIndex (f : C(X,Y)) (hf : f x = y)
    (h : (FundamentalGroup.map f x).range.FiniteIndex) : (FundamentalGroup.mapOfEq f hf).range.FiniteIndex := by
  subst y
  rw [show FundamentalGroup.mapOfEq f rfl = FundamentalGroup.map f x from MonoidHom.ext (based_map_eq f)]
  exact h

end
end ZilberPink.PathCover
