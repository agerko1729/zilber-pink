import ZilberPink.SpinBiMap
import ZilberPink.SpinCrossNeutral
import ZilberPink.PermutedSpinAlgebra
import ZilberPink.PermutedSpinNeutral

/-!
# The projected discrepancies of matched summands agree up to a scalar
-/

/-!
## Restricting and extending infinitesimal comparisons
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted.BetweenBlocks

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
variable {r : ℕ} {I : Type*}

open Matrix Infinitesimal
open scoped Matrix.Norms.Frobenius
variable {δ : ArithmeticDerivation} {x : ℂ} {F : ℂ → Mat r} {N : Mat r} {n : ℕ}

open AffineLine PlaneVariation
variable {P : Finset ℂ} {W : Variation (model P) r} {i : Space P}
    {a b : Fin 3 → ℤ} {H H' : ℂ → Mat 3} {v w : ℂ → Vec 3} {s t : ℂ} {R : RationalChange 3}
    {L T : Block r}

theorem restrict_sub (L T : Block r) (A B : Mat r) :
    restrict L T (A-B) = restrict L T A - restrict L T B := by
  simp only [restrict,Matrix.mul_sub,Matrix.sub_mul]

theorem restrict_action (L T : Block r) (D : ℂ → Mat r) (A : Mat 3) (s t : ℂ) :
    restrict L T (deltaAction D (insert L T A) s t) = Cross.deltaAction (L.proj.l ∘ D) (T.proj.l ∘ D) A s t := by
  unfold deltaAction Cross.deltaAction insert
  rw [restrict_sub]
  simp only [restrict,Function.comp_apply,MTQuotient.l_apply,Matrix.mul_assoc,L.proj.right_inv,Matrix.mul_one]
  rw [←Matrix.mul_assoc T.proj.q T.proj.sectionMap,T.proj.right_inv,Matrix.one_mul]

theorem quotient_action {ι : Type} [Fintype ι] (K : Blocks W ι) (h : ∀ j, (K.part j).Traceless N) (j : ι) :
    (K.part j).proj.q * N = (K.part j).proj.l N * (K.part j).proj.q := by
  classical
  let Q := (K.part j).proj
  have he (k) : Q.q * N * (K.part k).proj.sectionMap = Q.l N * Q.q * (K.part k).proj.sectionMap := by
    by_cases hh : j = k
    · subst k
      change Q.q * N * Q.sectionMap = Q.l N * Q.q * Q.sectionMap
      rw [Matrix.mul_assoc (Q.l N),Q.right_inv,Matrix.mul_one,MTQuotient.l_apply]
    have hd : Q.q * (K.part k).proj.sectionMap = 0 := K.disjoint j k hh
    rw [Matrix.mul_assoc Q.q,(h k).lift,←Matrix.mul_assoc,hd,Matrix.zero_mul,Matrix.mul_assoc,hd,Matrix.mul_zero]
  suffices hh : (Q.q * N) * (1:Mat r) = (Q.l N * Q.q) * (1:Mat r) by simpa only [Matrix.mul_one] using hh
  rw [←K.total,Matrix.mul_sum,Matrix.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by rw [←Matrix.mul_assoc,he,Matrix.mul_assoc]

theorem insert_action {ι : Type} [Fintype ι] (K : Blocks W ι) (h : ∀ j, (K.part j).Traceless N) (j k : ι)
    {A : Mat 3} (he : (K.part k).proj.l N * A = A * (K.part j).proj.l N) :
    N * insert (K.part j) (K.part k) A = insert (K.part j) (K.part k) A * N := by
  simp only [insert,←Matrix.mul_assoc,(h k).lift]
  simp only [Matrix.mul_assoc,quotient_action K h j]
  rw [←Matrix.mul_assoc ((K.part k).proj.l N),he,Matrix.mul_assoc]
end
end ZilberPink.Fuchsian.SpinSquare.Permuted.BetweenBlocks

/-!
## An algebraic relation on a mixed branch in a product of two punctured lines
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted.BetweenBlocks

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
variable {r : ℕ} {I : Type*}

open Matrix Infinitesimal
open scoped Matrix.Norms.Frobenius
variable {δ : ArithmeticDerivation} {x : ℂ} {F : ℂ → Mat r} {N : Mat r} {n : ℕ}

open AffineLine PlaneVariation
variable {P : Finset ℂ} {W : Variation (model P) r} {i : Space P}
    {a b : Fin 3 → ℤ} {H H' : ℂ → Mat 3} {v w : ℂ → Vec 3} {s t : ℂ} {R : RationalChange 3}
    {L T : Block r}

theorem not_max (hw : W.weight = 0) (ht : ∀ᶠ t' in 𝓝 t, L.Good W i a H v t')
    (hs : T.Good W i b H' w s) (he : Cross.Similarity L.Q T.Q R) (hm : Cross.Match v w R.l t s) :
    (paired W hw).dimPointLie ⟨line P t,line P s⟩ ≠ (paired W hw).data.g (whole _) := by
  intro hmax
  have h := ht.self_of_nhds
  have hg := pair_germ W hw h.2.1 hs.2.1 hmax (rational L T R) (intertwines h hs he hm)
  apply not_fixed h.2.2.2
  filter_upwards [ht,(line_curve P).near h.1 hg] with y hy hg
  have hv := restricts hy hs (hg.2.maps_step (W.polarized _ _ hy.2.1).basis (W.polarized _ _ hs.2.1).basis 1)
  rw [restrict_insert] at hv
  simpa only [rayMatch,R.vl,one_mulVec] using (hv.reverse hy.2.2.2.nonzero).compose hm

open MvPolynomial

theorem equation (hw : W.weight = 0) (he : Cross.Similarity L.Q T.Q R) {f : ℂ → ℂ}
    (hf : AnalyticAt ℂ f x)
    (h : ∀ᶠ t in 𝓝 x, L.Good W i a H v t ∧ T.Good W i b H' w (f t) ∧ Cross.Match v w R.l t (f t)) :
    ∃ p : Plane.Poly, (∀ᶠ t in 𝓝 x, eval ![t,f t] p = 0) ∧ ∃ᶠ t in 𝓝 x, eval ![t,f t] (pderiv 1 p) ≠ 0 := by
  let A := ThreePointOptima.base P
  obtain ⟨S,hS,hn,hm⟩ := countable_nonmaximal (A:=A.product A) (paired W hw)
  have ha : AnalyticAt ℂ (fun t : ℂ => x+t) 0 := analyticAt_const.add analyticAt_id
  have ht : Tendsto (fun t : ℂ => x+t) (𝓝 0) (𝓝 x) := by simpa only [add_zero] using ha.continuousAt.tendsto
  have hh : ∀ᶠ t in 𝓝 0, ∃ z ∈ locus S, Plane.coords (P:=P) (Q:=P) z = ![x+t,f (x+t)] := by
    filter_upwards [ht.eventually h.eventually_nhds] with t h'
    obtain ⟨h₁,h₂,h₃⟩ := h'.self_of_nhds
    have hv := not_max hw (h'.mono fun _ hk => hk.1) h₂ he h₃
    exact ⟨⟨line P (x+t),line P (f (x+t))⟩,hm _ hv,by simp only [Plane.coords,coord_line h₁.1,coord_line h₂.1]⟩
  have hg : AnalyticAt ℂ (fun t : ℂ => f (x+t)) 0 := (show AnalyticAt ℂ f (x+0) by simpa using hf).comp ha
  obtain ⟨p,hp,hz⟩ := Plane.equation (P:=P) (Q:=P) hS hn hg hh
  obtain ⟨q,hq,hq'⟩ := Legendre.PlaneGraph.frequently_simple hp hz
  have hr : Tendsto (fun t : ℂ => t-x) (𝓝 x) (𝓝 0) := by
    simpa using (show ContinuousAt (fun t : ℂ => t-x) x by fun_prop).tendsto
  refine ⟨q,?_,fun h => hq' (ht.eventually h)⟩
  filter_upwards [hr.eventually hq] with t hu
  simpa only [add_sub_cancel] using hu
end
end ZilberPink.Fuchsian.SpinSquare.Permuted.BetweenBlocks

/-! ## Comparison up to a scalar -/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted.BetweenBlocks

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates
variable {r : ℕ} {I : Type*}

open Matrix Infinitesimal
open scoped Matrix.Norms.Frobenius
variable {δ : ArithmeticDerivation} {x : ℂ} {F : ℂ → Mat r} {N : Mat r} {n : ℕ}

open AffineLine PlaneVariation
variable {P : Finset ℂ} {W : Variation (model P) r} {i : Space P}
    {a b : Fin 3 → ℤ} {H H' : ℂ → Mat 3} {v w : ℂ → Vec 3} {s t : ℂ} {R : RationalChange 3}
    {L T : Block r}

variable {B : ℂ → Mat r}

theorem comparison (hw : W.weight = 0) (ht : ∀ᶠ t in 𝓝 x, L.Good W i a H v t)
    (hs : ∀ᶠ t in 𝓝 x, T.Good W i b H' w t)
    (hF : ∀ᶠ t in 𝓝 x, AtSite W i F t ∧ Sample δ F B t)
    (hD : Neutral L.Q v (L.proj.l ∘ discrepancy δ F B) x)
    (hE : Neutral T.Q w (T.proj.l ∘ discrepancy δ F B) x)
    (he : Cross.Similarity L.Q T.Q R) (hm : Cross.Match v w R.l x x) :
    ∃ c : ℂ, T.proj.l (discrepancy δ F B x) * R.l - R.l * L.proj.l (discrepancy δ F B x) = c • R.l := by
  have hv := ht.self_of_nhds.2.2.2
  obtain ⟨f,hx,hf,h⟩ := Cross.exists_match hv hs.self_of_nhds.2.2.2 he hm
  have hf' : Tendsto f (𝓝 x) (𝓝 x) := by simpa only [hx] using hf.continuousAt.tendsto
  obtain ⟨p,hp,hn⟩ := equation hw he hf (ht.and ((hf'.eventually hs).and h))
  obtain ⟨d,hd,hu⟩ := Metric.mem_nhds_iff.mp
    (hf.eventually_analyticAt.and ((ht.and hF).and ((hf'.eventually (hs.and hF)).and h)))
  let U := Metric.ball x d
  have hU : U ∈ 𝓝 x := Metric.ball_mem_nhds x hd
  have ha : AnalyticOnNhd ℂ f U := fun _ hy => (hu hy).1
  have hh (y : ℂ) (hy : y ∈ U) : Sample δ F B y ∧ Sample δ F B (f y) :=
    ⟨(hu hy).2.1.2.2,(hu hy).2.2.1.2.2⟩
  have hstep (y : ℂ) (hy : y ∈ U) (N : Mat r) :
      FilteredLine.upper W.label (bridge F N y (f y)) ↔
        ∀ q, MapsTo N.mulVec (step W.label (W.H i (line P y)) q) (step W.label (W.H i (line P (f y))) q) := by
    rw [bridge_filtered _ (hh y hy).2.det]
    simp only [(hu hy).2.1.2.1.2.2,(hu hy).2.2.1.2.1.2.2]
  apply Cross.scalar_on_branch hv hD hE hf' hx he (h.and (ht.mono fun _ hg => hg.2.2.2.nonzero))
  filter_upwards [hU] with t ht'
  let D := discrepancy δ F B
  let M := deltaAction D (insert L T R.l) x (f x) - deltaAction D (insert L T R.l) t (f t)
  have hM (y : ℂ) (hy : y ∈ U) : Cross.Match v w (restrict L T M) y (f y) := by
    apply restricts (hu hy).2.1.1 (hu hy).2.2.1.1
    apply (hstep y hy M).mp _ 1
    intro j k hj
    apply comparison_agrees Metric.isOpen_ball (convex_ball _ _).isPreconnected (mem_of_mem_nhds hU) ht' ha hh hp hn
      (insert L T R.l) (rational L T R) _ y hy
    intro z hz
    obtain ⟨⟨h₁,_⟩,⟨h₂,_⟩,h₃⟩ := (hu hz).2
    apply (hstep z hz _).mpr _ j k hj
    exact (intertwines h₁ h₂ he h₃).maps_step (W.polarized _ _ h₁.2.1).basis (W.polarized _ _ h₂.2.1).basis
  have hk : ∀ᶠ y in 𝓝 x, rayMatch v (R.v * restrict L T M) y y := by
    filter_upwards [hU] with y hy
    exact ((hu hy).2.2.2.reverse (hu hy).2.1.1.2.2.2.nonzero).compose (hM y hy)
  obtain ⟨c,hc⟩ := scalar_of_ray hv.polarized hv.shape hv.analytic hv.nonzero hv.highest hv.moving hv.null hk
  refine ⟨c,?_⟩
  have hR := congrArg (fun X : Mat 3 => R.l * X) hc
  simpa only [←mul_assoc,R.lv,one_mul,mul_smul_comm,mul_one,M,restrict_sub,restrict_action,hx,D] using hR
end
end ZilberPink.Fuchsian.SpinSquare.Permuted.BetweenBlocks
