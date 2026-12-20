import ZilberPink.GaloisMarkLift

/-! Changing the marked point intertwines arithmetic actions up to a common inner conjugation. -/

namespace ZilberPink.RiemannCover

open PathCover Set Function Filter
open scoped Topology
noncomputable section

variable {P : Finset ℂ} {x y : punctured P} (γ : Path x y)

theorem profiniteAction_change (σ : baseAut x) (τ : baseAut y) (he : σ.val = τ.val) :
    ∃ h : Completed y, ∀ a : Completed x,
      profiniteAction y τ (changeCompleted γ a) = h * changeCompleted γ (profiniteAction x σ a) * h⁻¹ := by
  obtain ⟨τ,hτ⟩ := τ
  change σ.val = τ at he
  subst τ
  obtain ⟨h,hh⟩ := Substitution.exists_path_correction γ σ hτ.1
  refine ⟨h,fun a => Substitution.Matches.unique (enough P) (matches_profiniteAction _ _ _) ?_⟩
  intro n M N d v
  obtain ⟨u,rfl⟩ := M.travel_surjective γ v
  rw [←M.travel_turn,←hh n M N d,←hh n M N d,matches_profiniteAction x σ a n M N d,
    N.travel_turn,←Equiv.Perm.mul_apply,←Equiv.Perm.mul_apply,←map_mul,←map_mul,inv_mul_cancel_right]

theorem Stable.change {K : Type} {χ : Completed x → K} {ψ : Completed y → K}
    (h : Stable χ) (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hx : IsAlgebraic ℚ x.val)
    (hi : ∀ a b, ψ (a*b*a⁻¹) = ψ b) (he : ∀ a, ψ (changeCompleted γ a) = χ a) :
    Stable ψ := by
  filter_upwards [h,eventually_in_baseAut hp hx] with g hg hk τ ht b
  let σ : baseAut x := ⟨τ.val,hk τ.val ht⟩
  obtain ⟨p,hp⟩ := profiniteAction_change γ σ τ rfl
  obtain ⟨a,rfl⟩ := changeCompleted_surjective γ b
  rw [hp,hi,he,he,hg σ ht]

end
end ZilberPink.RiemannCover
