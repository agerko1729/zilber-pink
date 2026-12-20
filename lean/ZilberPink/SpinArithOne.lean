import ZilberPink.SpinArithLive
import ZilberPink.SpinArithPin
import ZilberPink.SpinDimensionLine
import ZilberPink.SpinFieldPoint

/-!
# Every ternary summand has orbit dimension one at a transcendental site
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Module Matrix Coordinates Set Function Filter
open scoped Topology
noncomputable section

open AffineLine
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}
    {z : Space P} (D : V.MonodromySplit (smooth P) z) (J : LieIdeal ℂ (D.movingLie ℂ))

open scoped Matrix.Norms.Frobenius
open PlaneVariation Infinitesimal
variable {δ : ArithmeticDerivation} {i : Space P} {x : ℂ}

namespace ArithFrame

variable {D} (E : ArithFrame D)

variable {J} {L : Block D.s} {a : Fin 3 → ℤ} {H : ℂ → Mat 3} {v : ℂ → Vec 3}

theorem rank_nonzero (hj : IsAtom J) (hl : Supported D J L) (hd : δ (coord i) ≠ 0)
    (hg : ∀ᶠ t in 𝓝 (coord i), L.Good D.moving.variation i a H v t)
    (hn : Neutral L.Q v (L.proj.l ∘ E.raw δ i) (coord i)) : Joint.rank hg.self_of_nhds.2.2.1.1 ≠ 0 := by
  intro hr
  let x := coord i
  have hv := hg.self_of_nhds.2.2.2
  obtain ⟨U,hU,S,hS,h⟩ := hn
  obtain ⟨R,hR,hR',c,hc,he⟩ := exists_point_rotation hv.polarized hv.shape hr hv.nonzero hv.highest hS
  have hx : x ∈ U := mem_of_mem_nhds hU
  obtain ⟨b,hb⟩ := h R hR hR' x hx x hx ⟨c,hc⟩
  obtain ⟨s,hs⟩ := he _ (PointField.derivative_eigen δ hv.nonzero hc)
  obtain ⟨t,ht⟩ := he _ (PointField.neutral_eigen (B:=L.proj.l (E.raw δ i x)) hb hc)
  apply E.not_eigen hj hl hd (hg.mono fun _ hu => hu.2.2.1) hv.nonzero hv.highest (t+s)
  change (L.proj.l (E.raw δ i x)).mulVec (v x) + δ ∘ v x = (t+s) • v x
  rw [ht,hs,add_smul]

include E in
theorem neutral_frames {ι : Type} [Fintype ι] (K : Blocks D.moving.variation ι)
    (hK : ∀ j, ∃ J, IsAtom J ∧ Supported D J (K.part j)) (hx : ¬ IsAlgebraic ℚ (coord i))
    (δ : ArithmeticDerivation) (j : ι) :
    ∃ (a : Fin 3 → ℤ) (H : ℂ → Mat 3) (v : ℂ → Vec 3), (∀ᶠ t in 𝓝 (coord i), (K.part j).Good D.moving.variation i a H v t) ∧
      Neutral (K.part j).Q v ((K.part j).proj.l ∘ E.raw δ i) (coord i) := by
  have hl (k) : ∃ u, (K.part k).Live D.moving.variation i u (coord i) := by
    obtain ⟨J,hj,hJ⟩ := hK k
    exact E.live hj hJ hx
  obtain ⟨_,v,⟨a,H,hv,hh⟩,hn⟩ := E.pinned K hK δ hl j
  exact ⟨a,H,v,Block.good_near hv hh ((E.site i).mono fun _ ht => ⟨ht.1.1,ht.1.2.1⟩),hn⟩

end ArithFrame

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
