import ZilberPink.YHQuadratic
import ZilberPink.YDLift

/-!
# Positive Hermitian metrics on a regular covering

The deck transformations are labelled by the group of
the representation. The proof only uses continuity,
preservation of fibers and transitivity in each fiber.
-/

namespace ZilberPink.Energy.Hermitian

open Filter Set Matrix
open scoped Topology Matrix.Norms.Elementwise ComplexOrder

structure FlatCover (F Ω : Type*) [TopologicalSpace Ω] where
  base : Set ℂ
  open_base : IsOpen base
  proj : Ω → base
  cover : IsCoveringMap proj
  onto : Function.Surjective proj
  deck : F → Ω → Ω
  continuous : ∀ a, Continuous (deck a)
  preserves : ∀ a p, proj (deck a p) = proj p
  transitive : ∀ p q, proj p = proj q → ∃ a, deck a p = q

variable {F Ω : Type*} [TopologicalSpace Ω] (X : FlatCover F Ω)

abbrev FlatCover.z (p : Ω) : ℂ := (X.proj p).val

theorem FlatCover.open_z : IsOpenMap X.z :=
  X.open_base.isOpenMap_subtype_val.comp X.cover.isOpenMap

def FlatCover.translate {D : Disk} (L : DiskLift X.proj D) (a : F) : DiskLift X.proj D where
  lift := X.deck a ∘ L.lift
  cont := (X.continuous a).comp L.cont
  proj z hz := by rw [Function.comp_apply, X.preserves, L.proj z hz]

variable [Group F] {r : ℕ} (ρ : F →* Mat r)

theorem unit_rep (a : F) : IsUnit (ρ a).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp ((Group.isUnit a).map ρ)

structure FlatMetric where
  value : Ω → Mat r
  pos : ∀ p, (value p).PosDef
  localForm : Ω → ℂ → Mat r
  smooth : ∀ p, ContDiffAt ℝ 1 (localForm p) (X.z p)
  agrees : ∀ p, value =ᶠ[𝓝 p] localForm p ∘ X.z
  equivariant : ∀ a p, value (X.deck a p) = (ρ a)ᴴ * value p * ρ a

namespace FlatMetric

variable {X ρ} (M : FlatMetric X ρ)

theorem local_eq (p : Ω) : M.localForm p (X.z p) = M.value p := (M.agrees p).eq_of_nhds.symm

theorem local_pos (p : Ω) : (M.localForm p (X.z p)).PosDef := by rw [M.local_eq]; exact M.pos _

theorem local_equivariant (a : F) (p : Ω) :
    M.localForm (X.deck a p) =ᶠ[𝓝 (X.z p)] (fun z => (ρ a)ᴴ * M.localForm p z * ρ a) := by
  have h := (M.agrees p).and ((X.continuous a).continuousAt.eventually (M.agrees (X.deck a p)))
  filter_upwards [X.open_z.image_mem_nhds h] with z hz
  obtain ⟨w, ⟨hw, he⟩, rfl⟩ := hz
  change M.value w = M.localForm p (X.z w) at hw
  change M.value _ = M.localForm _ (X.proj (X.deck a w)).val at he
  rw [X.preserves, M.equivariant, hw] at he
  exact he.symm

end FlatMetric
end ZilberPink.Energy.Hermitian
