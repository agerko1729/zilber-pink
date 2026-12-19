import ZilberPink.FrameTaylorTransport
import ZilberPink.CauchyJetCancellation

namespace ZilberPink.ArithmeticFrame

open Set Function Filter
open scoped Topology
noncomputable section


open RiemannCover FrameTaylor MonoidAlgebra
variable {P : Finset ℂ} {n : ℕ} {M : Model P n} {G : Type} [Group G]

private theorem branch_natural (E : Arrow M M) (x : M.Ω) :
    ∀ᶠ t in 𝓝 (0:ℂ), (M.S.A.chart (E.map x)).lift ((M.π (E.map x)).val+t) =
      E.map ((M.S.A.chart x).lift ((M.π x).val+t)) := by
  let T := M.S.A.chart x
  let U := M.S.A.chart (E.map x)
  let p := (M.π x).val
  have ht : T.lift p = x := T.recover (M.S.A.mem x)
  have hq : Tendsto (fun t : ℂ => p+t) (𝓝 0) (𝓝 p) := by
    simpa using ((continuous_const (y := p)).add continuous_id).tendsto (0:ℂ)
  have hy : E.map (T.lift p) ∈ U.region := ht.symm ▸ M.S.A.mem (E.map x)
  filter_upwards [hq.eventually (T.open_domain.eventually_mem (T.project (M.S.A.mem x))),
    hq.eventually ((E.continuous.comp T.cont).continuousAt.eventually (U.open_image.eventually_mem hy))]
    with t ht hu
  have hh := U.recover hu
  change U.lift (M.π (E.map (T.lift (p+t)))).val = E.map (T.lift (p+t)) at hh
  rw [E.proj,show (M.π (T.lift (p+t))).val = p+t from T.proj _ ht] at hh
  rw [E.proj]
  exact hh

namespace Frame
variable {D : Deck M G} {h : M.IsArithmetic} (A : Frame D h)
    {I : Type} [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)

private theorem permute_of (g : G) : permute ℂ ρ (of ℂ G g) = (ρ g)⁻¹.permMatrix ℂ := by
  simp [permute]

/-- Relabeling both germs uses inverse permutations on coordinate indices. -/
theorem germ_action (g : G) (x : M.Ω) :
    ∀ᶠ t in 𝓝 (0:ℂ), A.germ ρ (D.act g x) true t = (ρ g)⁻¹.permMatrix ℂ * A.germ ρ x true t ∧
      A.germ ρ (D.act g x) false t * (ρ g)⁻¹.permMatrix ℂ = A.germ ρ x false t := by
  filter_upwards [branch_natural (D.arrow g) x] with t ht
  unfold germ
  rw [ht]
  let y := (M.S.A.chart x).lift ((M.π x).val+t)
  rw [← permute_of ρ g]
  change permute ℂ ρ (A.value (D.act g y)) = _ * permute ℂ ρ (A.value y) ∧
    permute ℂ ρ (A.inverse (D.act g y)) * _ = permute ℂ ρ (A.inverse y)
  constructor
  · rw [A.action,map_mul]
  rw [A.inverse_action,← map_mul,mul_assoc,← map_mul,inv_mul_cancel,map_one,mul_one]

end Frame
end
end ZilberPink.ArithmeticFrame
