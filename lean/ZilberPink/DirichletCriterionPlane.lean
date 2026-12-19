import ZilberPink.DirichletCriterionMotion
import ZilberPink.DirichletCriterionRound
import ZilberPink.ZVConfiguration
import ZilberPink.ZVRelative
import ZilberPink.ZVMoveCover

/-!
# Small holomorphic motions of the reference plane
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Set Cut Hermitian Function MeasureTheory
open scoped Topology ContDiff
noncomputable section

structure Deformation (U : Set ℂ) where
  e : ℂ → ℂ ≃ₜ ℂ
  smooth : ∀ t, ContDiff ℝ ∞ (e t : ℂ → ℂ)
  inv : ∀ t, ContDiff ℝ ∞ ((e t).symm : ℂ → ℂ)
  bound : ∀ t x, ‖fderiv ℝ (e t) x - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/16
  joint : ∀ t ∈ U, ∀ z : ℂ, Smooth (fun p : Point => e p.1 p.2) (t,z)
  holo : ∀ t ∈ U, ∀ z, DifferentiableAt ℂ (fun s => e s z) t

namespace Deformation

variable {U : Set ℂ} (B : Deformation U)

def centeredMap (t s : ℂ) := (B.e t).symm.trans (B.e s)

theorem centered (ho : IsOpen U) {t : ℂ} (ht : t ∈ U) (z : ℂ) :
    MotionGerm (fun p => B.centeredMap t p.1 p.2) t z := by
  let q := fun p : Point => (p.1,(B.e t).symm p.2)
  have hq : ContDiff ℝ ∞ q := contDiff_fst.prodMk ((B.inv t).comp contDiff_snd)
  refine ⟨?_,.of_forall fun _ => (B.e t).apply_symm_apply _,?_⟩
  · filter_upwards [(hq.continuous.tendsto (t,z)).eventually (B.joint t ht ((B.e t).symm z))] with p hp
    exact hp.comp p hq.contDiffAt
  · filter_upwards [(continuous_fst.tendsto (t,z)).eventually (ho.eventually_mem ht)] with p hp
    exact B.holo p.1 hp ((B.e t).symm p.2)

def domains (D : Set ℂ) (s : ℂ) := B.e s '' D

theorem map_domains (D : Set ℂ) (t s : ℂ) : B.centeredMap t s '' B.domains D t = B.domains D s := by
  rw [domains,← image_comp]
  have he : (B.centeredMap t s) ∘ (B.e t) = B.e s := funext fun z => congrArg (B.e s) ((B.e t).symm_apply_apply z)
  rw [he]
  rfl

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ} (X : FlatCover F Ω) {ρ : F →* Mat r}

abbrev covers (s : ℂ) := moveCover X (B.e s)

def marking (s : ℂ) : MarkedMotion X (B.covers X s) :=
  moveMarking X (B.e s) ((B.smooth s).of_le (by simp)) ((B.inv s).of_le (by simp))

variable {X}

def reference (K : FlatMetric X ρ) (s : ℂ) : FlatMetric (B.covers X s) ρ :=
  (B.marking X s).backward.pull K

theorem integrable {K : FlatMetric X ρ} (hi : IntegrableOn K.baseDensity X.base) (s : ℂ) :
    IntegrableOn (B.reference K s).baseDensity (B.covers X s).base := by
  let M := B.marking X s
  have h := M.bounded_of_near (show (1:ℝ)/16 ≤ 1/4 by norm_num) (fun z _ => B.bound s z)
  exact (M.backward.compare (M.bounded_backward h) K hi).1

theorem deck (h : RightDeck X) (s : ℂ) : RightDeck (B.covers X s) := ⟨h.one,h.mul,h.free⟩

omit [Group F] in
theorem punctures {P : Finset ℂ} (hp : X.base = (P : Set ℂ)ᶜ) (s : ℂ) :
    ∃ Q : Finset ℂ, (B.covers X s).base = (Q : Set ℂ)ᶜ := by
  classical
  refine ⟨P.image (B.e s),?_⟩
  change B.e s '' X.base = _
  rw [hp,image_compl_eq (B.e s).bijective,Finset.coe_image]

end Deformation

end
end ZilberPink.Energy.Dirichlet
