import ZilberPink.PermutedSpinSystem
import ZilberPink.SpinFieldVelocity
import ZilberPink.MotionSpectrumFixed
import ZilberPink.ConjugateMovingOriginal

/-!
# An arithmetic moving frame and its uncorrected field variations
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

structure ArithFrame where
  U : FilteredLine.Data D.s
  sites : ∀ t ∈ P, IsAlgebraic ℚ t
  regular : FilteredLine.RationalInParameter P U
  arithmetic : FilteredLine.Defined P U
  C : Realization D.moving.variation (U none)
  adapted : FlatForm.Adapted C (fun _ => 1)
  bracket : ∀ x u v, C.bracket (D.E.br ℂ) x u v = FilteredLine.bracket U (coord x) u v

theorem arithFrame_of_ternary (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (ht : TernaryIdeals D) :
    Nonempty (ArithFrame D) := by
  have ha : ArithmeticConnection V :=
    (ScottMotion.arithmetic_iff_omissions hp (ScottMotion.defaultMark_algebraic P)).mpr (omits_ternary D ht _)
  obtain ⟨U,⟨hr,_,C,hf,hb⟩,hu⟩ := ha.presentation hp D
  exact ⟨U,hp,hr,hu,C,hf,hb⟩

namespace ArithFrame

variable {D} (E : ArithFrame D)

def raw (δ : ArithmeticDerivation) (i : Space P) : ℂ → Mat D.s :=
  discrepancy δ (E.C.C i) (fun _ => 0)

theorem vel (δ : ArithmeticDerivation) (k : Option (Fin D.s)) (hx : x ∉ P) :
    arithVel δ (E.U k) x = 0 :=
  PointField.arithmetic_velocity δ (E.arithmetic k) (E.regular k) E.sites hx

theorem site (i : Space P) :
    ∀ᶠ t in 𝓝 (coord i), AtSite D.moving.variation i (E.C.C i) t ∧
      Agrees E.C i t ∧ DiskFlow.Fundamental (E.U none) (E.C.C i) t := by
  filter_upwards [(PathCover.isOpen_punctured P).eventually_mem (coord_notMem i),E.adapted.flat_steps i,
    agrees_near E.C i,E.C.equation_near i] with t ht hm hg hd
  exact ⟨⟨ht,hm.1,by simpa only [FlatForm.flat,mul_one] using hm.2⟩,hg,hd⟩

theorem sample (δ : ArithmeticDerivation) (i : Space P) :
    ∀ᶠ t in 𝓝 (coord i), Sample δ (E.C.C i) (fun _ => 0) t := by
  filter_upwards [(E.site i).eventually_nhds] with t ht
  refine Sample.of_system (E.regular none) ht.self_of_nhds.1.1 ?_
    (ht.mono fun _ hu => hu.2.2.2) ht.self_of_nhds.2.2.1
  filter_upwards [ht] with u hu
  simpa only [SolvesAt,E.vel δ none hu.1.1,mul_zero,zero_mul,sub_zero,zero_add] using
    hasDerivAt_const u (0:Mat D.s)

end ArithFrame

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
