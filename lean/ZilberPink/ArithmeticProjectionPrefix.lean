import ZilberPink.ArithmeticProjectionSnoc

/-!
# Local analytic sections for projections of arithmetic relation loci
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open Metric Module
namespace LowerDimension
variable {k n d : ℕ} {A : Set (Vec k)} {U : Set (Vec n)} {F : Vec n → Vec k}

open Specialization Fuchsian.Infinitesimal.Equations

theorem lift_prefix (k : ℕ) (x : Vec (n+k)) :
    ∃ f : Vec n → Vec (n+k), AnalyticAt ℂ f (x ∘ Fin.castAdd k) ∧ f (x ∘ Fin.castAdd k) = x ∧
      (∀ y, f y ∘ Fin.castAdd k = y) ∧ ∀ᶠ y in 𝓝 (x ∘ Fin.castAdd k), Specialization.Specializes (x ∘ Fin.castAdd k) y →
        Specialization.Specializes x (f y) := by
  induction k with
  | zero => exact ⟨id,analyticAt_id,rfl,fun _ => rfl,Eventually.of_forall fun _ h => h⟩
  | succ k ih =>
    let t : Vec (n+k) := Fin.init x
    obtain ⟨f,hf,hc,he,hg⟩ := ih t
    obtain ⟨g,ha,hb,hi,hh⟩ := lift_snoc (x (Fin.last (n+k))) t
    have ht : Fin.snoc t (x (Fin.last (n+k))) = x := Fin.snoc_init_self x
    rw [ht] at hb hh
    have hn : t ∘ Fin.castAdd k = x ∘ Fin.castAdd (k+1) := rfl
    rw [hn] at hf hc hg
    refine ⟨g ∘ f,(hc.symm ▸ ha).comp hf,by simp only [Function.comp_apply,hc,hb],?_,?_⟩
    · intro y
      change Fin.init (g (f y)) ∘ Fin.castAdd k = y
      rw [hi,he]
    filter_upwards [hg,(hc ▸ hf.continuousAt.tendsto).eventually hh] with y hg hh hy
    exact hh (hg hy)

theorem specializes_equal {x y : Vec n} (h : Specialization.Specializes x y) {i j : Fin n} (he : x i = x j) : y i = y j := by
  have ht := h (MvPolynomial.X i - MvPolynomial.X j)
  simp only [MvPolynomial.eval₂_sub,MvPolynomial.eval₂_X,sub_eq_zero] at ht
  exact ht he

/-- Repeated coordinates are allowed. The section respects the projection
on the relation locus of the smaller tuple. -/
theorem lift_projection (x : Vec k) (π : Fin n → Fin k) :
    ∃ f : Vec n → Vec k, AnalyticAt ℂ f (x ∘ π) ∧ f (x ∘ π) = x ∧
      ∀ᶠ y in 𝓝 (x ∘ π), Specialization.Specializes (x ∘ π) y → Specialization.Specializes x (f y) ∧ f y ∘ π = y := by
  let b := Fin.append (x ∘ π) x
  have he : b ∘ Fin.castAdd k = x ∘ π := funext fun i => Fin.append_left _ _ i
  have hu : b ∘ Fin.natAdd n = x := funext fun i => Fin.append_right _ _ i
  obtain ⟨f,hf,hc,hr,hh⟩ := lift_prefix k b
  rw [he] at hf hc hh
  refine ⟨fun y => f y ∘ Fin.natAdd n,analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mp hf _,by simp only [hc,hu],?_⟩
  filter_upwards [hh] with y hh hs
  have hv := specializes_proj (Fin.natAdd n) (hh hs)
  rw [hu] at hv
  refine ⟨hv,funext fun i => ?_⟩
  exact (specializes_equal (hh hs) ((congrFun hu (π i)).trans (congrFun he i).symm)).trans (congrFun (hr y) i)

end LowerDimension
end
end ZilberPink.Coordinates
