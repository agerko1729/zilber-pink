import ZilberPink.BraidTwistMotion
import ZilberPink.BraidTwistMirror
import ZilberPink.CharacterSquare

/-! The twist conjugates the small loop by the unit circle and fixes the outer loop. -/

namespace ZilberPink.BraidTwist

open Set Function Matrix Coordinates Module
noncomputable section

open AffineLine PathCover Energy.Characters Legendre Filter unitInterval
open scoped Topology

abbrev Γ := FundamentalGroup Surface base

def classOf (γ : Path base base) : Γ := .fromPath (.mk γ)

def α : MulAut Γ := changePlane.loops

def around := classOf (circle false)
def small := classOf (circle true)
def reflected := classOf outer

theorem fixes_far (γ : Path base base) (hγ : ∀ t, 1 ≤ ‖(γ t).val‖) : α (classOf γ) = classOf γ := by
  rw [α,classOf,changePlane.loops_apply]
  congr 2
  exact Path.ext (funext fun t => Subtype.ext (twist_outer _ (hγ t)))

theorem around_fixed : α around = around :=
  fixes_far _ (by intro t; simp [circle_val,arc,c])

theorem reflected_fixed : α reflected = reflected := fixes_far _ outer_far

theorem small_moved : α small = around * small * around⁻¹ := by
  let γ := circle true
  let F : C(I × I,Surface) := ⟨fun p => ⟨rotate p.1.val (γ p.2).val,inner_off _ _ (arc_norm true _)⟩,
    (rotate_continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp (γ.continuous.comp continuous_snd)))).subtype_mk _⟩
  have h₀ (t) : F (0,t) = γ t := Subtype.ext (rotate_zero _)
  have h₁ (t) : F (1,t) = changePlane.onPath γ t := rfl
  have hr (t : I) : rotate t.val 1 = (circle false t).val := by
    rw [rotate_outer _ _ (by simp),mul_one,circle_val]
    simp [arc,c]
  have hl (t) : F (t,0) = circle false t := by
    apply Subtype.ext
    change rotate t.val (γ 0).val = _
    rw [γ.source]
    exact hr t
  have hr' (t) : F (t,1) = circle false t := by
    apply Subtype.ext
    change rotate t.val (γ 1).val = _
    rw [γ.target]
    exact hr t
  have hh := commute_square F h₀ h₁ hl hr'
  rw [small,α,classOf,changePlane.loops_apply]
  exact eq_mul_inv_iff_mul_eq.mpr hh.symm

theorem iterates (k : ℕ) : (α^k) (small * reflected) = around^k * small * (around^k)⁻¹ * reflected := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ']
    change α ((α^k) (small * reflected)) = _
    rw [ih,map_mul,map_mul,map_mul,map_inv,map_pow,around_fixed,reflected_fixed,small_moved,pow_succ]
    group

end
end ZilberPink.BraidTwist
