import ZilberPink.ParameterRootIdentity
import ZilberPink.CharacterUnmarkedHeight

/-!
# A puncture configuration on a chosen root component from local equations
-/

namespace ZilberPink.Energy.Characters

open Function Set Filter
open scoped Topology
noncomputable section

open Separation Polynomial
namespace Equation

open PathCover
namespace System
variable {P : Finset ℂ} {n q : ℕ} (S : System P n) (b : S.graph)

/-- The distinguished labels give sites and inverse differences.
The inverse equations only have to hold as germs at the center. -/
structure Labels (q : ℕ) where
  site : Fin q → Fin n
  gap : Fin q → Fin q → Fin n
  germ : ∀ i j, i ≠ j → ∀ᶠ x in 𝓝 (S.center b),
    (S.coord b x (site i) - S.coord b x (site j)) * S.coord b x (gap i j) = 1

namespace Labels
variable {S b} (L : S.Labels b q)

def point (x : S.Curve b) (i : Fin q) := S.coord b x (L.site i)
def sites (x : S.Curve b) := Finset.univ.image (L.point x)

theorem inverse (x : S.Curve b) {i j : Fin q} (h : i ≠ j) :
    (L.point x i - L.point x j) * S.coord b x (L.gap i j) = 1 := by
  let g := fun t : Fin (n+1) → ℂ => (t (L.site i).succ-t (L.site j).succ)*t (L.gap i j).succ-1
  have ha (y) : AnalyticAt ℂ g y := by
    have ht (k : Fin (n+1)) : AnalyticAt ℂ (fun t : Fin (n+1) → ℂ => t k) y :=
      analyticAt_pi_iff.mp analyticAt_id k
    exact (((ht _).sub (ht _)).mul (ht _)).sub analyticAt_const
  exact sub_eq_zero.mp (S.identity b ha ((L.germ i j h).mono fun _ hy => sub_eq_zero.mpr hy) x)

theorem injective (x : S.Curve b) : Injective (L.point x) := by
  intro i j he
  by_contra h
  have hh := L.inverse x h
  simp only [he,sub_self,zero_mul,zero_ne_one] at hh

theorem configuration : Configuration (S.toLine b) q L.sites := by
  intro x
  obtain ⟨g,h,k⟩ := S.analytic b x
  refine ⟨fun i t => g t (L.site i),fun i => analyticAt_pi_iff.mp h _,?_⟩
  filter_upwards [k] with y hy
  simp only [← hy]
  refine ⟨L.injective y,?_⟩
  change range (L.point y) = ↑(L.sites y)
  simp [sites]

theorem data {k : ℕ} (hp : ∀ i, SmallEquation k (S.p i)) (x : S.Curve b) :
    DataAt P k (fieldHeight k) (S.toLine b x).val (L.sites x) := by
  have hv (i : Fin n) : HasHeight P k (fieldHeight k) (S.toLine b x).val (S.coord b x i) :=
    ⟨S.p i,(hp i).heightData (S.ne_zero i) (S.deleted i),
      (S.mem_roots _ i _).mp (x.val.property i)⟩
  constructor
  · intro y hy
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
    exact hv (L.site i)
  intro y hy z hz h
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
  rw [inv_eq_of_mul_eq_one_right (L.inverse x (fun he => h (congrArg (L.point x) he)))]
  exact hv _

end Labels
end System
end Equation
end
end ZilberPink.Energy.Characters
