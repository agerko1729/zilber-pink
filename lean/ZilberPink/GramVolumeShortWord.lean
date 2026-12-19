import ZilberPink.ArithmeticFrameMonomials
import ZilberPink.ParameterClopenCover
import ZilberPink.RiemannArithmeticLoops
import ZilberPink.Energy.Schreier
import ZilberPink.ZTPunctured

namespace ZilberPink.GramVolume

open Set Function Filter
open scoped Topology
noncomputable section

open RiemannCover PathCover
variable {P : Finset ℂ} {w : punctured P} {n : ℕ} (M : Model P n) [ConnectedSpace M.Ω]

theorem short_word (S : Set (FundamentalGroup (punctured P) w)) (hS : Submonoid.closure S = ⊤)
    (x y : M.layer w) :
    ∃ v : List (FundamentalGroup (punctured P) w), (∀ a ∈ v, a ∈ S) ∧
      v.length < M.S.degree ∧ M.S.cover.monodromy v.prod.toPath x = y := by
  letI := (isOpen_punctured P).locPathConnectedSpace
  letI := Energy.Characters.Equation.path_local M.S.cover.isLocalHomeomorph
  letI : PathConnectedSpace M.Ω := PathConnectedSpace.of_locPathConnectedSpace
  letI := basedFiberAction M.S.cover w
  obtain ⟨g,hg⟩ := M.permutes_reaches w (u := x) (v := y) (PathConnectedSpace.joined _ _)
  obtain ⟨v,hv,hl,he⟩ := Energy.short_representative S x (toFinite _) hS g
  have hsub : reachedFiber M.π x.val ⊆ M.π ⁻¹' {w} := fun _ h => h.1.trans x.property
  rw [orbit_ncard_reachedFiber] at hl
  exact ⟨v,hv,hl.trans_le ((ncard_le_ncard hsub (M.S.size w).1).trans_eq (M.S.size w).2),he.trans hg⟩

omit [ConnectedSpace M.Ω] in
theorem card_group {G : Type} [Group G] (D : ArithmeticFrame.Deck M G) (x : M.Ω) :
    Nat.card G = M.S.degree := by
  let f : G → M.layer (M.π x) := fun g => ⟨D.act g x,(D.arrow g).proj x⟩
  have hi : Injective f := by
    intro a b h
    have he : (D.arrow a).map x = (D.arrow b).map x := congrArg Subtype.val h
    have hk : (D.arrow (a⁻¹*b)).map x = x := by rw [D.mul,← he,← D.mul,inv_mul_cancel,D.one]
    exact inv_mul_eq_one.mp (D.free _ _ hk)
  have hs : Surjective f := by
    intro y
    obtain ⟨g,hg⟩ := D.transitive x y.val y.property.symm
    exact ⟨g,Subtype.ext hg⟩
  exact (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩)).trans (M.S.size _).2

end
end ZilberPink.GramVolume
