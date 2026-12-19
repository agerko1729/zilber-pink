import ZilberPink.RiemannMomentCover
import ZilberPink.RiemannArithmeticFiber
import ZilberPink.RiemannArithmeticPath
import ZilberPink.RiemannMomentTransfer
import ZilberPink.RiemannMomentConstructible

/-!
# A deformation to algebraic coefficient data preserving the covering map
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
namespace Moments
open Coordinates
variable {n d m : ℕ}

variable {P : Finset ℂ} (a : Base d n m P)

abbrev Fixed := Fiber (moving d n m P).proj a

def includePoint (u : (plane a).Total) : Fixed a :=
  ⟨⟨((a,u.val.1),u.val.2),u.property⟩,rfl⟩

def forgetPoint (u : Fixed a) : (plane a).Total :=
  ⟨(u.val.val.1.2,u.val.val.2),by
    have h := u.val.property
    have he : u.val.val.1.1 = a := u.property
    change Satisfies u.val.val.1.1.val u.val.val.1.2.val u.val.val.2 at h
    rwa [he] at h⟩

def fixedEquiv : (plane a).Total ≃ₜ Fixed a where
  toFun := includePoint a
  invFun := forgetPoint a
  left_inv _ := rfl
  right_inv u := Subtype.ext (Subtype.ext (Prod.ext (Prod.ext u.property.symm rfl) rfl))
  continuous_toFun := by unfold includePoint; fun_prop
  continuous_invFun := by unfold forgetPoint; fun_prop

theorem move {b : Base d n m P} (h : Joined a b) :
    ∃ e : (plane a).Total ≃ₜ (plane b).Total, ∀ x, (plane b).proj (e x) = (plane a).proj x := by
  obtain ⟨e,he⟩ := exists_homeomorph_fiber (moving d n m P).cover h
  exact ⟨(fixedEquiv a).trans (e.trans (fixedEquiv b).symm),fun x => he (includePoint a x)⟩

theorem exists_arithmetic_move (h : ∀ z ∈ P, IsAlgebraic ℚ z) :
    ∃ b : Base d n m P, (∀ i, IsAlgebraic ℚ (b.val i)) ∧
      ∃ e : (plane a).Total ≃ₜ (plane b).Total, ∀ x, (plane b).proj (e x) = (plane a).proj x := by
  obtain ⟨b,hb,hab⟩ := (test_good P).exists_algebraic_path
    (fun σ _ hx => good_transform σ.toRingEquiv (algebraic_preserves h σ) hx) a
  exact ⟨b,hb,move a hab⟩

end Moments

end
end ZilberPink.RiemannCover
