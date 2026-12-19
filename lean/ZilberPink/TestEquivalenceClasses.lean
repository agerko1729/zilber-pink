import ZilberPink.TestSamples
import ZilberPink.TestProjectiveRelation

/-!
# Finite nonempty samples of the classes of a closed equivalence relation
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open AffineTest
namespace ProjectiveModel

variable {X A : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n) (f : X → A)

private theorem same (x y : X) {v : Vec n}
    (h : v ∈ M.representatives {t | f t = f x}) (k : v ∈ M.representatives {t | f t = f y}) :
    f x = f y := by
  obtain ⟨a,ha,u,hu,hv⟩ := h
  obtain ⟨b,hb,w,hw,he⟩ := k
  have h₁ : M.rep a = (u⁻¹*w) • M.rep b := by rw [mul_smul,← he,hv,inv_smul_smul₀ hu]
  have h₂ := M.injective a b _ (mul_ne_zero (inv_ne_zero hu) hw) h₁
  exact ha.symm.trans ((congrArg f h₂).trans hb)

theorem sample_classes (h : IsClosed {t : M.Product M | f t.fst = f t.snd}) :
    ∃ (Q : Set (Fin n ⊕ Fin n → ℂ)) (B : ℕ) (F : X → Finset (Vec n)),
      Test Q ∧ (∀ x, (F x).card ≤ B) ∧
      (∀ j x, M.rep x j ≠ 0 → fiber Q (M.chart j x) = ↑(F x)) ∧
      ∀ x y, F x = F y ↔ f x = f y := by
  classical
  obtain ⟨S,hS,he⟩ := M.test_fibers M h
  obtain ⟨Q,hQ,B,hB⟩ := hS.samples
  have hh (x) : ∃ j, M.rep x j ≠ 0 := by
    by_contra! hn
    exact M.nonzero x (funext hn)
  choose j hj using hh
  let u x := M.chart (j x) x
  have hu (x) : fiber S (u x) = M.representatives {t | f t = f x} := he x _ (hj x)
  choose F hc hF using fun x => hB (u x)
  refine ⟨Q,B,F,hQ.test,hc,?_,fun x y => ?_⟩
  · intro i x hi
    exact (hQ.equal _ _ ((he x i hi).trans (hu x).symm)).trans (hF x)
  constructor
  · intro h'
    have hn : (fiber S (u x)).Nonempty := by
      rw [hu]
      exact ⟨_,x,rfl,1,one_ne_zero,rfl⟩
    obtain ⟨v,hv⟩ := hQ.inhabited _ hn
    have hy : v ∈ fiber Q (u y) := by rwa [hF,← h',← hF]
    exact M.same f x y ((hu x) ▸ hQ.subset _ hv) ((hu y) ▸ hQ.subset _ hy)
  intro h'
  have hk := hQ.equal (u x) (u y) (by rw [hu,hu,h'])
  rw [hF,hF] at hk
  exact Finset.coe_injective hk

end ProjectiveModel
end
end ZilberPink.Coordinates
