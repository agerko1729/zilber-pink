import ZilberPink.AAGCurveBasepoint
import ZilberPink.RelativePuncturesDefs

/-!
# Reflection of nullhomotopic loops
-/

namespace ZilberPink.PathCover

open Function Path.Homotopic.Quotient

variable {X Y T B : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]

def ReflectsAt (f : C(X,Y)) (x : X) : Prop :=
  ∀ γ : Path x x, mk (γ.map f.continuous) = refl (f x) → mk γ = refl x

variable {x y : X} {f : C(X,Y)}

theorem reflectsAt_iff : ReflectsAt f x ↔ Injective (FundamentalGroup.map f x) := by
  constructor
  · intro h
    apply (MonoidHom.ker_eq_bot_iff _).mp
    apply le_bot_iff.mp
    intro a ha
    obtain ⟨γ,hγ⟩ := mk_surjective a.toPath
    change FundamentalGroup.fromPath (mk γ) = a at hγ
    subst a
    exact h γ ha
  intro h γ he
  exact h (a₁ := FundamentalGroup.fromPath (mk γ)) (a₂ := 1) he

theorem ReflectsAt.change (h : ReflectsAt f x) (γ : Path x y) : ReflectsAt f y := by
  apply reflectsAt_iff.mpr
  intro a b he
  let e := FundamentalGroup.fundamentalGroupMulEquivOfPath γ.symm
  apply e.injective
  apply reflectsAt_iff.mp h
  unfold e
  rw [map_change_point,map_change_point,he]

theorem ReflectsAt.comp {g : C(Y,T)} (hf : ReflectsAt f x) (hg : ReflectsAt g (f x)) :
    ReflectsAt (g.comp f) x := fun γ h => hf γ (hg (γ.map f.continuous) h)

theorem ReflectsAt.of_comp {g : C(Y,T)} (h : ReflectsAt (g.comp f) x) : ReflectsAt f x := by
  intro γ he
  exact h γ (congrArg (fun a : Path.Homotopic.Quotient (f x) (f x) => a.map g) he)

theorem reflectsAt_homeo (e : X ≃ₜ Y) (x : X) : ReflectsAt (⟨e,e.continuous⟩ : C(X,Y)) x := by
  let g : C(Y,X) := ⟨e.symm,e.symm.continuous⟩
  apply ReflectsAt.of_comp (g := g)
  rw [show g.comp ⟨e,e.continuous⟩ = ContinuousMap.id X from ContinuousMap.ext e.symm_apply_apply]
  exact fun _ h => h

def fiberIncl (φ : X → B) (b : B) : C({x // φ x = b},X) := ⟨Subtype.val,continuous_subtype_val⟩

def FiberInjective (φ : X → B) : Prop := ∀ b x, ReflectsAt (fiberIncl φ b) x

theorem FiberInjective.homeo {φ : X → B} {ψ : Y → B} (h : FiberInjective ψ) (e : X ≃ₜ Y)
    (he : ∀ x, ψ (e x) = φ x) : FiberInjective φ := by
  intro b x
  let g : {x // φ x = b} ≃ₜ {y // ψ y = b} := e.subtype (fun t => by rw [he])
  exact ReflectsAt.of_comp (g := ⟨e,e.continuous⟩) ((reflectsAt_homeo g x).comp (h b (g x)))

end ZilberPink.PathCover
