import ZilberPink.FrameSpecialization
import ZilberPink.TupleChart

/-!
# Extending a local arithmetic specialization by one coordinate
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Metric Module
namespace LowerDimension
variable {k n d : ℕ} {A : Set (Vec k)} {U : Set (Vec n)} {F : Vec n → Vec k}

open Specialization Fuchsian.Infinitesimal.Equations

theorem lift_cons (z : ℂ) (x : Vec n) :
    ∃ f : Vec n → ℂ, AnalyticAt ℂ f x ∧ f x = z ∧ ∀ᶠ y in 𝓝 x, Specialization.Specializes x y →
      Specialization.Specializes (Fin.cons z x) (Fin.cons (f y) y) := by
  rcases free_or_graph z x with h | ⟨f,hf,he,hg,_⟩
  · exact ⟨fun _ => z,analyticAt_const,rfl,Eventually.of_forall fun y => (h z y).mpr⟩
  refine ⟨f,hf,he,?_⟩
  have ht : Tendsto (fun y => (f y,y)) (𝓝 x) (𝓝 (z,x)) := by
    rw [← he];exact hf.continuousAt.tendsto.prodMk_nhds tendsto_id
  exact (ht.eventually hg).mono fun _ hy hs => hy.mpr ⟨hs,rfl⟩

private theorem snoc_eq (z : ℂ) (x : Vec n) :
    Fin.cons z x ∘ (Fin.snoc Fin.succ 0 : Fin (n+1) → Fin (n+1)) = Fin.snoc x z := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

theorem lift_snoc (z : ℂ) (x : Vec n) :
    ∃ f : Vec n → Vec (n+1), AnalyticAt ℂ f x ∧ f x = Fin.snoc x z ∧
      (∀ y, Fin.init (f y) = y) ∧ ∀ᶠ y in 𝓝 x, Specialization.Specializes x y → Specialization.Specializes (Fin.snoc x z) (f y) := by
  obtain ⟨g,hg,he,hh⟩ := lift_cons z x
  refine ⟨fun y => Fin.snoc y (g y),?_,by simp only [he],fun y => by simp,?_⟩
  · apply analyticAt_pi_iff.mpr
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using hg
    · simpa only [Fin.snoc_castSucc,id_eq] using (analyticAt_pi_iff.mp (analyticAt_id (𝕜:=ℂ) (z:=x)) j)
  filter_upwards [hh] with y hy hs
  have ht := specializes_proj (Fin.snoc Fin.succ 0 : Fin (n+1) → Fin (n+1)) (hy hs)
  rwa [snoc_eq,snoc_eq] at ht

end LowerDimension
end
end ZilberPink.Coordinates
