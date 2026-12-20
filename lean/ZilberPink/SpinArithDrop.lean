import ZilberPink.SpinArithOne
import ZilberPink.SpinBiDrop
import ZilberPink.SpinBiPersist
import ZilberPink.SmoothMarkedDescent

/-!
# No orbit drop of the moving system at a transcendental site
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

variable {ι : Type} [Fintype ι] (K : Blocks D.moving.variation ι)
    (hK : ∀ j, ∃ J, IsAtom J ∧ Supported D J (K.part j))

include hK E in
theorem algebraic_of_drop (h : D.moving.variation.pointOrbitRank i < D.moving.variation.data.a (whole _)) :
    IsAlgebraic ℚ (coord i) := by
  by_contra hx
  let W := D.moving.variation
  obtain ⟨δ,hd⟩ := exists_derivation hx
  choose a H v hg hn using E.neutral_frames K hK hx δ
  have hs : ∀ᶠ t in 𝓝 (coord i), ∀ j, (K.part j).Good W i (a j) (H j) (v j) t :=
    eventually_all.mpr hg
  have hi := E.site i
  have hh := (drop_iff_ray D K hK hi.self_of_nhds.1.2.1 hs.self_of_nhds).mp (by simpa only [line_coord] using h)
  rcases hh with ⟨j,hj⟩|⟨j,k,hjk,R,hr,hm⟩
  · obtain ⟨J,hJ,hL⟩ := hK j
    exact E.rank_nonzero hJ hL hd (hg j) (hn j) hj
  have ht (l) : (K.part l).Traceless (E.raw δ i (coord i)) := by
    obtain ⟨J,_,hL⟩ := hK l
    exact (E.traceless J hL δ i).self_of_nhds
  have hp := BetweenBlocks.persists K D.moving.weighted.weight j k (hg j) (hg k) hd
    ((hi.mono fun _ hu => hu.1).and (E.sample δ i)) ht (hn j) (hn k) hr hm
  have hb : (model P).Near i (fun t => W.pointOrbitRank t < W.data.a (whole _)) := by
    refine (near_coord (hi.and (hs.and hp))).mono fun t h' => ?_
    have hu := (drop_iff_ray D K hK h'.1.1.2.1 h'.2.1).mpr (.inr ⟨j,k,hjk,R,hr,h'.2.2⟩)
    simpa only [line_coord] using hu
  obtain ⟨t,_,_,hlt,_,_,he,_⟩ := W.exists_max_group_near_smooth (smooth P) (L:=whole _) (mem_univ i) (W.covers i) hb
  exact hlt.ne he

end ArithFrame

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
