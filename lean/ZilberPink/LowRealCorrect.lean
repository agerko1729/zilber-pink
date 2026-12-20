import ZilberPink.LowRealUnique

/-!
# Correcting real algebraic coordinates over a moderate independent sequence
-/

namespace ZilberPink.Precision.LowReal

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates MvPolynomial
variable {d n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ}
    {b : ℕ → Vec d} {x y : ℕ → ℂ}

theorem correct_real (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hi : IndependentResidue L u g b) (hb : ∀ i, Moderate L u g (fun a => b a i))
    (hr : ∀ a, star (b a) = b a) (hx : Moderate L u g x) (hz : ∀ a, star (x a) = x a)
    {f : ℕ → MvPolynomial (Fin (d+1)) ℂ} (hf : LowHeight L u f)
    (hn : ∀ᶠ a in (L : Filter ℕ), f a ≠ 0)
    (he : Negligible L u g (fun a => eval (Fin.cons (x a) (b a)) (f a))) :
    ∃ y : ℕ → ℂ, (∀ a, star (y a) = y a) ∧ Negligible L u g (fun a => x a - y a) ∧ Root L u b y := by
  obtain ⟨w,hw,hh⟩ := hi.correct hu hf hn he
  have ht : Root L u b w := by
    refine ⟨f,hf,?_⟩
    filter_upwards [hi.specialize_ne hf hn,hh] with a ha hh
    exact ⟨ha,(eval_eq_eval_mv_eval' _ _ _).trans hh⟩
  have hm : Moderate L u g w := by simpa only [sub_sub_cancel] using hx.sub hu hw.moderate
  have hs : Negligible L u g (fun a => star (x a - w a)) :=
    hw.of_norm_le (.of_forall fun _ => (norm_star _).le)
  have hl : Negligible L u g (fun a => w a - star (w a)) := by
    refine (hs.sub hu hw).congr (.of_forall fun a => ?_)
    dsimp only
    rw [star_sub,hz]
    ring
  let y := fun a => if star (w a) = w a then w a else 0
  have hv : ∀ a, star (y a) = y a := by
    intro a
    unfold y
    split
    · assumption
    exact star_zero _
  have he : w =ᶠ[(L : Filter ℕ)] y := (ht.real hu hi hb hr hm hl).mono fun a ha => (if_pos ha).symm
  refine ⟨y,hv,hw.congr (he.mono fun _ h => congrArg _ h),?_⟩
  obtain ⟨p,hp,hh⟩ := ht
  refine ⟨p,hp,?_⟩
  filter_upwards [hh,he] with a ha he
  rwa [←he]
end
end ZilberPink.Precision.LowReal
