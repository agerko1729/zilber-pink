import ZilberPink.LowRealUnique
import ZilberPink.RealScaleRepresentative
import ZilberPink.AASRepresentative

/-!
# Real representatives of the residue relations of varying low-height equations
-/

/-!
## Correcting real algebraic coordinates over a moderate independent sequence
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

/-!
## Real representatives with a gap for all low-height polynomial sequences
-/

namespace ZilberPink.Precision.LowReal

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates MvPolynomial
variable {d n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ}
    {b : ℕ → Vec d} {x y : ℕ → ℂ}

variable {v : ℕ → Vec n} (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hv : ∀ i, Moderate L u g (fun a => v a i))
include hu hv

theorem real_gap (hr : ∀ a, star (v a) = v a) :
    ∃ w : ℕ → Vec n, (∀ a, star (w a) = w a) ∧
      (∀ i, Negligible L u g (fun a => v a i - w a i)) ∧ Gap L u g w := by
  classical
  obtain ⟨d,j,hj,he⟩ := exists_independent_residue hu v
  let b := fun a => v a ∘ j
  have h (i : Fin n) : ∃ z : ℕ → ℂ, (∀ a, star (z a) = z a) ∧ Negligible L u g (fun a => v a i - z a) ∧
      (i ∈ range j → ∀ a, z a = v a i) ∧ (i ∉ range j → Root L u b z) := by
    have hs (a) : star (v a i) = v a i := congrFun (hr a) i
    by_cases hi : i ∈ range j
    · exact ⟨fun a => v a i,hs,by simpa using negligible_zero L u g,fun _ _ => rfl,fun h => (h hi).elim⟩
    obtain ⟨f,hf,hn,hq⟩ := he i hi
    have hb (a) : star (b a) = b a := funext fun k => congrFun (hr a) (j k)
    obtain ⟨z,hz,hh,ht⟩ := correct_real hu hj (fun k => hv (j k)) hb (hv i) hs hf hn hq
    exact ⟨z,hz,hh,fun h => (hi h).elim,fun _ => ht⟩
  choose z hz hh hc ht using h
  let w := fun a i => z i a
  have hm (i) : Moderate L u g (fun a => w a i) := by
    simpa only [sub_sub_cancel] using (hv i).sub hu (hh i).moderate
  have he (a) : w a ∘ j = v a ∘ j := funext fun i => hc (j i) ⟨i,rfl⟩ a
  refine ⟨w,fun a => funext fun i => hz i a,hh,gap hu hm j (by simpa only [he] using hj) ?_⟩
  simpa only [he] using ht

theorem almost_real_gap (hr : ∀ i, Negligible L u g (fun a => ((v a i).im:ℂ))) :
    ∃ w : ℕ → Vec n, (∀ a, star (w a) = w a) ∧
      (∀ i, Negligible L u g (fun a => v a i - w a i)) ∧ Gap L u g w := by
  let D : RealScale.Data := ⟨L,u,g,hu⟩
  let x : Fin n → D.R := fun i => ⟨_,hv i⟩
  let y := fun i => RealScale.Data.realPart (x i)
  let s := fun a i => D.coord a (y i)
  have hs (a) : star (s a) = s a := funext fun i => (RealScale.Data.realPart_real (x i)).at a
  have he (i) : Negligible L u g (fun a => v a i - s a i) :=
    (D.reduce_eq _ _).mp (RealScale.Data.realPart_reduce (z:=x i) (hr i)).symm
  obtain ⟨w,hw,hh,hg⟩ := real_gap (v:=s) hu (fun i => (y i).property) hs
  exact ⟨w,hw,fun i => by simpa only [sub_add_sub_cancel] using (he i).add hu (hh i),hg⟩
end
end ZilberPink.Precision.LowReal

/-! ## Representing the residue relations -/

namespace ZilberPink.Precision.LowReal

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates MvPolynomial
variable {d n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ}
    {b : ℕ → Vec d} {x y : ℕ → ℂ}

open Separation
variable {v : ℕ → Vec n}

theorem exists_residue_prime (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hv : ∀ i, Moderate L u g (fun a => v a i))
    (hr : ∀ i, Negligible L u g (fun a => ((v a i).im:ℂ))) :
    ∃ (w : ℕ → Vec n) (N : Locus.MaximalSystem L u w), (∀ a, star (w a) = w a) ∧
      (∀ i, Negligible L u g (fun a => v a i - w a i)) ∧ Gap L u g w ∧
      ∀ q : ℕ → JetRing n, LowHeight L u q →
        (Negligible L u g (fun a => eval (v a) (q a)) ↔ ∀ᶠ a in (L : Filter ℕ), q a ∈ (N.prime a).asIdeal) := by
  obtain ⟨w,hw,he,hg⟩ := almost_real_gap hu hv hr
  obtain ⟨N⟩ := Locus.exists_maximalSystem hu.2 w
  refine ⟨w,N,hw,he,hg,fun q hq => ?_⟩
  have hd := (hq.eval hu hv he).2
  rw [N.low_iff hu.2 hq]
  constructor
  · intro h
    apply hg q hq
    simpa only [sub_sub_cancel] using h.sub hu hd
  intro h
  exact hd.congr (h.mono fun a ha => by simp only [ha,sub_zero])

end
end ZilberPink.Precision.LowReal
