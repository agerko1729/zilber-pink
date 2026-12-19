import ZilberPink.FineScale
import ZilberPink.FineSheet

/-!
# Fine polydisks on a moving arithmetic locus

The same projection works at every exponent above
the moderateness threshold. The Lipschitz bound
depends only on the dimension.
-/

namespace ZilberPink.Precision.Locus

open Filter Metric Coordinates Separation MvPolynomial
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {x : ℕ → Vec n}
    (N : MaximalSystem L u x)

namespace MaximalSystem

theorem exists_fine_sheets (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hg : Gap L u g x) :
    ∃ j : Fin (dimension N.s) ↪ Fin n, ∀ κ : ℝ, g < κ →
      ∀ᶠ a in (L : Filter ℕ), Nonempty (N.FineSheet a j (fineRadius u κ a)) := by
  have ht : ∀ᶠ a in (L : Filter ℕ), ∃ j : Fin (dimension N.s) ↪ Fin n, Nonempty (N.TangentLift a j) :=
    .of_forall N.exists_tangentLift
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp ht
  refine ⟨j,fun κ hκ => ?_⟩
  let d : ℝ := 1 + dimension N.s
  have hR := negligible_fineRadius hu hκ (32*d)
  have hb : ∀ᶠ a in (L : Filter ℕ), ∀ w ∈ ball (x a) (32*d*fineRadius u κ a),
      d*‖fderiv ℂ (N.delta a) w - ContinuousLinearMap.id ℂ (Vec n)‖ ≤ 1/2 := by
    apply eventually_ball_of_negligible hR
    intro w hw
    have h := (N.negligible_derivative_delta hu hm hg hw).tendsto_zero hu
    have he := (tendsto_const_nhds (x := d)).mul h.norm
    rw [norm_zero,mul_zero] at he
    exact he.eventually (eventually_le_nhds (by norm_num))
  filter_upwards [hj,hb,N.system.zero] with a hj hb hz
  obtain ⟨T⟩ := hj
  rw [mul_assoc] at hb
  exact T.exists_fineSheet (Real.exp_pos _) hz hb

namespace FineSheet

variable {N} {a : ℕ} {j : Fin (dimension N.s) ↪ Fin n} {R : ℝ} (F : N.FineSheet a j R)

theorem displacement {t} (h : t ∈ ball (x a ∘ j) R) : dist (F.lift t) (x a) ≤ 2*dimension N.s*R := by
  have he := F.lipschitz t h (x a ∘ j) (mem_ball_self F.pos)
  rw [F.center] at he
  exact he.trans (mul_le_mul_of_nonneg_left (mem_ball.mp h).le (by positivity))

theorem lift_mem {t} (h : t ∈ ball (x a ∘ j) R) : F.lift t ∈ ball (x a) (32*((1+dimension N.s)*R)) := by
  apply mem_ball.mpr
  refine (F.displacement h).trans_lt ?_
  rw [← mul_assoc]
  exact mul_lt_mul_of_pos_right (by linarith [Nat.cast_nonneg (α := ℝ) (dimension N.s)]) F.pos

end FineSheet
end MaximalSystem
end
end ZilberPink.Precision.Locus
