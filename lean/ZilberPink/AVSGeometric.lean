import ZilberPink.AVSExtension
import ZilberPink.AVSLoop

/-!
# Restriction to the two geometric groups

The kernel is the product of the two copies of the
normal subgroup, viewed inside the fiber product.
Its image is exactly the sandwich action of their
two matrix images.
-/

namespace ZilberPink.Arithmetic

variable {Γ : Type*} [Group Γ] (N : Subgroup Γ) [N.Normal]

abbrev fiberKernel : Subgroup (fiberPair N) :=
  (N.prod N).subgroupOf (fiberPair N)

def fiberLift (a b : N) : fiberKernel N :=
  ⟨fiberGeometric N a b, a.property, b.property⟩

theorem fiberLift_surjective (g : fiberKernel N) :
    ∃ a b : N, fiberLift N a b = g := by
  exact ⟨⟨g.val.val.1,g.property.1⟩, ⟨g.val.val.2,g.property.2⟩, rfl⟩

end ZilberPink.Arithmetic

namespace ZilberPink.Coordinates.Variation.SquareSpan

open Set Arithmetic EndHodge HodgeSum

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} {V : Variation M r} {z : X} {hs : M.Smooth}
    (B : V.SquareSpan z hs) {K Γ : Type*} [Field K] [CharZero K] [Group Γ]
    {N : Subgroup Γ} (R : V.monodromyGroup z → Square ℤ r)
    (hR : ∀ j, (R j).map (Int.castRingHom ℂ) = j.val.l) (σ : N →* Square K r)
    (he : Submodule.span K (range σ) = Submodule.span K (range fun j => (R j).map (Int.castRingHom K)))
    (ρ : Γ →* Square K r) (hz : ∀ g, InClosure K (range σ) (ρ g)) [N.Normal]

noncomputable def geometricAction : fiberKernel N →* Square K B.s :=
  (B.fiberAction R hR σ he ρ hz).comp (fiberKernel N).subtype

variable (hr : ∀ a : N, ρ a = σ a)

include hr

theorem geometricAction_lift (a b : N) :
    B.geometricAction R hR σ he ρ hz (fiberLift N a b) = B.sandwichMatrix K (σ a⁻¹) (σ b) :=
  B.fiberAction_geometric R hR σ he ρ hz hr a b

theorem range_geometricAction :
    range (B.geometricAction R hR σ he ρ hz) =
      (fun t : Square K r × Square K r => B.sandwichMatrix K t.1 t.2) '' (range σ ×ˢ range σ) := by
  apply Subset.antisymm
  · rintro _ ⟨g, rfl⟩
    obtain ⟨a,b,rfl⟩ := fiberLift_surjective N g
    exact ⟨(_, _), ⟨mem_range_self a⁻¹, mem_range_self b⟩, (B.geometricAction_lift R hR σ he ρ hz hr a b).symm⟩
  rintro _ ⟨⟨L, P⟩, ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩, rfl⟩
  refine ⟨fiberLift N a⁻¹ b, ?_⟩
  rw [B.geometricAction_lift R hR σ he ρ hz hr, inv_inv]

variable (S : B.sub.variation.monodromyGroup ⟨z,z⟩ → Square ℤ B.s)
    (hS : ∀ j, (S j).map (Int.castRingHom ℂ) = j.val.l)

include hS

theorem loops_subset_geometricAction (hl : range (fun j => (R j).map (Int.castRingHom K)) ⊆ range σ) :
    range (fun j => (S j).map (Int.castRingHom K)) ⊆ range (B.geometricAction R hR σ he ρ hz) := by
  rw [B.range_geometricAction R hR σ he ρ hz hr, ← B.range_sandwichMatrix K R hR S hS]
  exact image_mono (prod_mono hl hl)

theorem geometricAction_eq_loops (hh : range σ = range fun j => (R j).map (Int.castRingHom K)) :
    range (B.geometricAction R hR σ he ρ hz) = range (fun j => (S j).map (Int.castRingHom K)) := by
  rw [B.range_geometricAction R hR σ he ρ hz hr, hh, B.range_sandwichMatrix K R hR S hS]

end ZilberPink.Coordinates.Variation.SquareSpan
