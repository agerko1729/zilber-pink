import ZilberPink.RationalAdvancePath
import ZilberPink.GradingProjectorAction

/-! The least denominator for the full projector is attained in
every native marking of maximal group dimension. -/

namespace ZilberPink.Coordinates.RationalAdvance

open Matrix Set Function Filter GradingProjector
open scoped Topology
noncomputable section

open EndHodge
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) {Y : Subvariety B.X} {x : B.X}

theorem clearsAtMax_iff (hx : x ∈ (Y : Set B.X)) (hm : V.dimPointLie x = V.data.g Y)
    (P : Projector (form (V.Q x)) (subspace (V.pointLieSpace x))) (n : ℕ) :
    ClearsAtMax V Y n ↔ ∃ d : ℤ, d ≠ 0 ∧ FixedSpan.Integral ((d:ℂ) • P.val) ∧ d.natAbs = n := by
  constructor
  · rintro ⟨z,hz,hg,T,d,hd,hi,hn⟩
    obtain ⟨γ,_,he⟩ := (V.label_eq_iff_path_smooth B.smooth le_rfl hz hx hg hm).mp rfl
    have hG := (V.pointGroup_transportedFrame γ).trans he
    have hR : lieSpace (rational_pointGroup V.weight V.label _ (V.polarized_transportedFrame γ).basis) =
        V.pointLieSpace x := by
      apply SetLike.coe_injective
      exact congrArg lie hG
    have ht := transport_projector V γ T
    rw [hR] at ht
    obtain ⟨S,hS⟩ := ht
    rw [S.unique P (EndHodge.polarized (V.polarized x x (V.covers x)))] at hS
    exact ⟨d,hd,(hS d).mp hi,hn⟩
  rintro ⟨d,hd,hi,hn⟩
  exact ⟨x,hx,hm,P,d,hd,hi,hn⟩

theorem least_at_max (hx : x ∈ (Y : Set B.X)) (hm : V.dimPointLie x = V.data.g Y)
    (P : Projector (form (V.Q x)) (subspace (V.pointLieSpace x))) :
    IsLeast {n : ℕ | ∃ d : ℤ, d ≠ 0 ∧ FixedSpan.Integral ((d:ℂ) • P.val) ∧ d.natAbs = n}
      (lieDenominator V Y) :=
  ⟨(clearsAtMax_iff V hx hm P _).mp (lieDenominator_spec V Y),
    fun _ hn => lieDenominator_le V ((clearsAtMax_iff V hx hm P _).mpr hn)⟩


end
end ZilberPink.Coordinates.RationalAdvance
