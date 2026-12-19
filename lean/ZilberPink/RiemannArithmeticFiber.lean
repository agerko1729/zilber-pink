import Mathlib.Topology.Homotopy.Lifting

/-!
# Identifying two fibers in a family of coverings

Moving the first coordinate along a path preserves the second
coordinate. Reversing the path gives the inverse homeomorphism.
-/

namespace ZilberPink.RiemannCover

open Function Set unitInterval

variable {E T X : Type*} [TopologicalSpace E] [TopologicalSpace T] [TopologicalSpace X]

abbrev Fiber (π : E → T × X) (s : T) := {e : E // (π e).1 = s}

variable {π : E → T × X} {s t : T}

private theorem exists_move (hc : IsCoveringMap π) (γ : Path s t) :
    ∃ F : C(Fiber π s,Fiber π t), ∀ y, ∃ δ : Path y.val (F y).val,
      ∀ u, π (δ u) = (γ u,(π y.val).2) := by
  let k : C(Fiber π s,E) := ⟨Subtype.val,continuous_subtype_val⟩
  let H : C(I × Fiber π s,T × X) := ⟨fun u => (γ u.1,(π u.2.val).2),
    (γ.continuous.comp continuous_fst).prodMk ((hc.continuous.comp (k.continuous.comp continuous_snd)).snd)⟩
  have hinit (y) : H (0,y) = π (k y) := Prod.ext (γ.source.trans y.property.symm) rfl
  let L := hc.liftHomotopy H k hinit
  have h₀ (y) : L (0,y) = y.val := hc.liftHomotopy_zero H k hinit y
  have hl (u : I) (y) : π (L (u,y)) = (γ u,(π y.val).2) :=
    congrFun (hc.liftHomotopy_lifts H k hinit) (u,y)
  have ht (y) : (π (L (1,y))).1 = t := (congrArg Prod.fst (hl 1 y)).trans γ.target
  let F : C(Fiber π s,Fiber π t) := ⟨fun y => ⟨L (1,y),ht y⟩,
    (L.continuous.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  exact ⟨F,fun y => ⟨⟨⟨fun u => L (u,y),L.continuous.comp (continuous_id.prodMk continuous_const)⟩,
    h₀ y,rfl⟩,fun u => hl u y⟩⟩

private theorem move_inverse (hc : IsCoveringMap π) (γ : Path s t)
    {x y z : E} (a : Path x y) (b : Path y z)
    (ha : ∀ u, π (a u) = (γ u,(π x).2)) (hb : ∀ u, π (b u) = (γ.symm u,(π y).2)) : z = x := by
  have he : (π y).2 = (π x).2 := by simpa only [a.target] using congrArg Prod.snd (ha 1)
  have hp : π ∘ b = π ∘ a.symm := by
    funext u
    change π (b u) = π (a (unitInterval.symm u))
    rw [hb,ha,he]
    rfl
  have eq := hc.eq_of_comp_eq b.continuous a.symm.continuous hp 0 (b.source.trans a.symm.source.symm)
  exact b.target.symm.trans ((congrFun eq 1).trans a.symm.target)

theorem exists_homeomorph_fiber (hc : IsCoveringMap π) (h : Joined s t) :
    ∃ F : Fiber π s ≃ₜ Fiber π t, ∀ y, (π (F y).val).2 = (π y.val).2 := by
  obtain ⟨γ⟩ := h
  obtain ⟨F,hF⟩ := exists_move hc γ
  obtain ⟨G,hG⟩ := exists_move hc γ.symm
  have hl (x) : G (F x) = x := by
    obtain ⟨a,ha⟩ := hF x
    obtain ⟨b,hb⟩ := hG (F x)
    exact Subtype.ext (move_inverse hc γ a b ha hb)
  have hr (y) : F (G y) = y := by
    obtain ⟨a,ha⟩ := hG y
    obtain ⟨b,hb⟩ := hF (G y)
    exact Subtype.ext (move_inverse hc γ.symm a b ha (by rwa [Path.symm_symm]))
  refine ⟨⟨⟨F,G,hl,hr⟩,F.continuous,G.continuous⟩,fun y => ?_⟩
  obtain ⟨δ,hδ⟩ := hF y
  change (π (F y).val).2 = (π y.val).2
  simpa only [δ.target] using congrArg Prod.snd (hδ 1)

end ZilberPink.RiemannCover
