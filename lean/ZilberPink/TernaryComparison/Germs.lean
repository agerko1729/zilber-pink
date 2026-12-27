import ZilberPink.SpinBiMap
import ZilberPink.SpinCrossJoint
import ZilberPink.TernaryRigidity.Branches
import ZilberPink.TernaryRigidity.Monodromy

/-!
# Matching two moving ternary fibers

For a pair of period lines matched by a rational similitude at their
marks, `cross_graph_ramified` constructs an algebraic analytic germ of
matches. This uses the countable algebraic locus of a drop in the point
Lie dimension. Either period line may have zero derivative at its mark.
-/

/-!
## The same moving lattice at a different mark

Pull the split back by the identity on the base. The charts change but
at the new mark the frame and integral monodromy matrices agree exactly.
-/

namespace ZilberPink.Coordinates.Variation.MonodromySplit
open AffineLine FlagJets.Recenter
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {z : Space P}
    (D : V.MonodromySplit (smooth P) z) (x : Space P)

abbrev rebase : (V.based (smooth P) z).MonodromySplit (smooth P) x :=
  pullSplit (A := LineProduct.base P) (B := LineProduct.base P)
    (model P).regular_id D x rfl rfl

theorem rebase_H (a : Space P) :
    (D.rebase x).moving.variation.H x a = D.moving.variation.H x a :=
  split_H (A := LineProduct.base P) (B := LineProduct.base P)
    (model P).regular_id D x rfl rfl a

theorem rebase_Q (a : Space P) :
    (D.rebase x).moving.variation.Q a = D.moving.variation.Q x := by
  let W := V.based (smooth P) z
  change D.E.form (EndHodge.form ((W.based (smooth P) x).Q a)) = D.E.form (EndHodge.form (W.Q x))
  rw [W.based_Q]

theorem rebase_integerPi :
    (D.rebase x).moving.variation.integerPiMatrices x = D.moving.variation.integerPiMatrices x := by
  let W := V.based (smooth P) z
  apply MonoidHom.ext
  intro g
  have hi : Function.Injective (fun A : Matrix (Fin D.s) (Fin D.s) ℤ => A.map (Int.castRingHom ℂ)) :=
    fun _ _ h => Matrix.ext fun i j => Int.cast_injective (congrFun (congrFun h i) j)
  apply hi
  refine ((D.rebase x).moving.variation.integerPiMatrices_cast x g).trans
    (Eq.trans ?_ (D.moving.variation.integerPiMatrices_cast x g).symm)
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  subst g
  have ht := (basedEnd (B := LineProduct.base P) D.moving x).intertwine_transport γ
  rw [end_transport, W.based_loop, ← W.end_transport, ← D.moving.intertwine_transport] at ht
  simpa only [← Matrix.mul_assoc, D.E.LA, Matrix.one_mul] using congrArg (fun T => D.E.L * T) ht

theorem rebase_dyadicPi :
    (D.rebase x).moving.variation.dyadicPi x = D.moving.variation.dyadicPi x :=
  congrArg Trace.dyadic (D.rebase_integerPi x)

end
end ZilberPink.Coordinates.Variation.MonodromySplit

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Coordinates AffineLine RiemannCover PathCover PlaneVariation
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {z : Space P}
    {D : V.MonodromySplit (smooth P) z} {J : LieIdeal ℂ (D.movingLie ℂ)} {B : Block D.s}

theorem Supported.rebase (hB : Supported D J B) (x : Space P) : Supported (D.rebase x) J B :=
  ⟨hB.image, hB.kills, fun i u v => by rw [D.rebase_Q]; exact hB.form x u v⟩

theorem onLine_rebase (D : V.MonodromySplit (smooth P) z) (b : punctured P) :
    onLine (D.rebase (mark b)).moving.variation b = onLine D.moving.variation b := by
  rw [onLine, D.rebase_dyadicPi]
  rfl

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-!
## A moving summand at a possibly critical point

The analytic vector does not vanish at the mark. Its projective
derivative only needs to be nonzero in a punctured neighborhood.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Matrix Coordinates Filter RiemannCover PathCover AffineLine PlaneVariation
open scoped Topology
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {W : Variation (model P) r} {b : punctured P}
    {L : Block r} {v : ℂ → Vec 3}

def Block.MovingGerm (L : Block r) (W : Variation (model P) r) (i : Space P)
    (v : ℂ → Vec 3) (x : ℂ) : Prop :=
  AnalyticAt ℂ v x ∧ v x ≠ 0 ∧ ∃ a H, ∀ᶠ t in 𝓝[≠] x, L.Good W i a H v t

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-!
## A highest vector at every mark of an individual rational ideal
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Matrix Coordinates Filter RiemannCover PathCover AffineLine PlaneVariation PuncturedLine
open scoped Topology
noncomputable section

variable {r : ℕ} {P : Finset ℂ} {V : Variation (model P) r} {z : Space P}
    {D : V.MonodromySplit (smooth P) z} {J : LieIdeal ℂ (D.movingLie ℂ)} {L : Block D.s}

theorem Supported.moving_germ (hL : Supported D J L) (hJ : IsAtom J) (i : Space P) :
    ∃ v a H, L.MovingGerm D.moving.variation i v (coord i) ∧ Shape a ∧
      L.atFrame D.moving.variation i a H (coord i) ∧ v (coord i) ∈ piece a H 1 := by
  obtain ⟨a, H, hf⟩ := exists_local_frame D J L hJ hL.image hL.kills i (hL.form i)
  obtain ⟨j, hj⟩ := block_has_positive D J L hJ hL.image hf
  have hu (k : Fin 3) : a k ≤ a j := by
    by_cases h : k = j
    · rw [h]
    exact (others_nonpositive hf.self_of_nhds.2.1 hj h).trans hj.le
  have hp := (PathCover.isOpen_punctured P).eventually_mem (coord_notMem i)
  have hb : ∀ᶠ t in 𝓝 (coord i), HorizontalAt 0 a L.Q H t := by
    filter_upwards [hf.eventually_nhds, hp] with t ht ht'
    exact horizontal_at ht' ht
  obtain ⟨v, ha, hn, hs⟩ := exists_analytic_column hb j
  have hh : ∀ᶠ t in 𝓝 (coord i), v t ∈ piece a (H t) (a j) :=
    hs.mono fun _ h => highest_piece hu h
  have hm : ∀ᶠ t in 𝓝[≠] (coord i), ∀ c : ℂ, deriv v t ≠ c • v t := by
    refine moving_ray ha hn fun hc => hn (block_fixed_step D J L hJ hL.image hf ?_)
    filter_upwards [hh, hc] with t ht ht'
    obtain ⟨c, he⟩ := ht'
    rw [he]
    exact piece_le_step hj.le (FiniteMonodromy.columns_smul ht c)
  have hk := ha.continuousAt.eventually_ne hn
  obtain ⟨t, ht, hpol, hv, hne, hstep⟩ :=
    (hm.and ((hb.and (ha.eventually_analyticAt.and (hk.and hs.eventually_nhds))).filter_mono
      nhdsWithin_le_nhds)).exists
  obtain ⟨hj', hshape⟩ := shape_of_moving_column hj hpol hv hne hstep ht
  rw [hj'] at hh
  refine ⟨v, a, H (coord i), ⟨ha, hn, a, H, ?_⟩, hshape, hf.self_of_nhds.2, hh.self_of_nhds⟩
  have hz : ∀ᶠ t in 𝓝 (coord i), pairing L.Q (v t) (v t) = 0 := by
    filter_upwards [hf, hh] with t hf hh
    exact hf.2.1.orthogonal _ _ _ _ hh hh (by omega)
  filter_upwards [hm, (hp.and (hf.and (ha.eventually_analyticAt.and (hk.and (hh.and
    hz.eventually_nhds))))).filter_mono nhdsWithin_le_nhds] with t ht h
  obtain ⟨hp, hf, hv, hk, hh, hz⟩ := h
  exact ⟨hp, hf.1, hf.2, hf.2.1, hshape, hv, hk, hh, ht, hz⟩

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-! Restricting a comparison between independently marked summands. -/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted.BetweenBlocks
open Matrix Coordinates Set AffineLine PlaneVariation
noncomputable section

variable {r : ℕ} {P P' : Finset ℂ} {W : Variation (model P) r} {U : Variation (model P') r}
    {i : Space P} {j : Space P'} {N : Mat r}
    {a b : Fin 3 → ℤ} {H H' : ℂ → Mat 3} {v w : ℂ → Vec 3} {s t : ℂ} {R : RationalChange 3}
    {L T : Block r}

theorem intertwines' (ht : L.Good W i a H v t) (hu : T.Good U j b H' w s)
    (he : Cross.Similarity L.Q T.Q R) (hm : Cross.Match v w R.l t s) :
    WeightZeroMap (insert L T R.l) W.label (W.H i (line P t)) U.label (U.H j (line P' s)) := by
  obtain ⟨c, hc⟩ := hm
  obtain ⟨_, _, hf, hv⟩ := ht
  obtain ⟨_, _, hg, hw⟩ := hu
  have hq : R.l.mulVec (v t) ∈ piece b (H' s) 1 := hc.symm ▸ FiniteMonodromy.columns_smul hw.highest c
  intro z hz
  have hR := he.torus hf.1 hg.1 hv.shape hw.shape hv.nonzero hv.highest hq z
  have hr : R.l * torusOperator 0 a (H t) z = torusOperator 0 b (H' s) z * R.l := by
    rw [←hR, RationalChange.act, mul_assoc, R.vl, mul_one]
  rw [insert, Matrix.mul_assoc, hf.2.1 z hz, ←Matrix.mul_assoc, Matrix.mul_assoc T.proj.sectionMap, hr,
    ←Matrix.mul_assoc T.proj.sectionMap, hg.2.2 z hz, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

theorem restricts' (ht : L.Good W i a H v t) (hs : T.Good U j b H' w s)
    (h : MapsTo N.mulVec (step W.label (W.H i (line P t)) 1) (step U.label (U.H j (line P' s)) 1)) :
    Cross.Match v w (restrict L T N) t s := by
  have hu := ht.2.2.1.2.2.maps_piece ht.2.2.1.1.basis (W.polarized _ _ ht.2.1).basis 1 ht.2.2.2.highest
  have hp := hs.2.2.1.2.1.maps_step (U.polarized _ _ hs.2.1).basis hs.2.2.1.1.basis 1 (h (piece_le_step le_rfl hu))
  rw [mulVec_mulVec, mulVec_mulVec] at hp
  exact highest_multiple hs.2.2.1.1 hs.2.2.2.shape hs.2.2.2.nonzero hs.2.2.2.highest hp
end
end ZilberPink.Fuchsian.SpinSquare.Permuted.BetweenBlocks

/-! ## A match forces a drop in the point Lie dimension -/

namespace ZilberPink.Fuchsian.SpinSquare
open Matrix Coordinates Filter Function Set MvPolynomial PathCover RiemannCover AffineLine PlaneVariation
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Permuted
variable {r : ℕ} {P P' : Finset ℂ} {W : Variation (model P) r} {U : Variation (model P') r}
    {L T : Block r} {v w : ℂ → Vec 3} {b : punctured P} {c : punctured P'} {R : RationalChange 3}
    {m n : Fin 3 → ℤ} {H G : ℂ → Mat 3} {x y : ℂ}

private theorem not_max_between (hw : W.weight = 0) (hu : U.weight = 0)
    (ht : ∀ᶠ t in 𝓝 x, L.Good W (mark b) m H v t) (hs : T.Good U (mark c) n G w y)
    (he : Cross.Similarity L.Q T.Q R) (hm : Cross.Match v w R.l x y) :
    (Cross.paired W U hw hu).dimPointLie ⟨line P x, line P' y⟩ ≠ (Cross.paired W U hw hu).data.g (whole _) := by
  intro hmax
  have h := ht.self_of_nhds
  have hg := Cross.pair_germ W U hw hu h.2.1 hs.2.1 hmax (BetweenBlocks.rational L T R)
    (BetweenBlocks.intertwines' h hs he hm)
  apply not_fixed h.2.2.2
  filter_upwards [ht, (line_curve P).near h.1 hg] with t ht hg
  have hv := BetweenBlocks.restricts' ht hs
    (hg.2.maps_step (W.polarized _ _ ht.2.1).basis (U.polarized _ _ hs.2.1).basis 1)
  rw [BetweenBlocks.restrict_insert] at hv
  simpa only [rayMatch, R.vl, one_mulVec] using (hv.reverse ht.2.2.2.nonzero).compose hm

end Permuted
end
end ZilberPink.Fuchsian.SpinSquare

/-!
## Matching two nonconstant analytic scalar germs

The source parameter is raised to the vanishing order of the target.
After factoring both germs, a simple-root equation determines the unit
in the target parameter.
-/

namespace ZilberPink.ComplexGerms
open Coordinates Filter
open scoped Topology
noncomputable section

private theorem factor_zero {u : ℂ → ℂ} {b : ℂ} (hu : AnalyticAt ℂ u b)
    (hu₀ : u b = 0) (hu' : ¬∀ᶠ t in 𝓝 b, u t = 0) :
    ∃ (n : ℕ) (A : ℂ → ℂ), 0 < n ∧ AnalyticAt ℂ A b ∧ A b ≠ 0 ∧
      ∀ᶠ t in 𝓝 b, u t = (t-b)^n * A t := by
  obtain ⟨n, A, hA, hA₀, he⟩ := hu.exists_eventuallyEq_pow_smul_nonzero_iff.mpr hu'
  refine ⟨n, A, Nat.pos_of_ne_zero fun hn => hA₀ ?_, hA, hA₀, he⟩
  simpa only [hn, pow_zero, one_smul, hu₀] using he.self_of_nhds.symm

theorem power_tendsto {d : ℕ} (hd : 0 < d) (b : ℂ) :
    Tendsto (fun t : ℂ => b + t^d) (𝓝[≠] 0) (𝓝[≠] b) := by
  have h : ContinuousAt (fun t : ℂ => b + t^d) 0 := by fun_prop
  have hh : Tendsto (fun t : ℂ => b + t^d) (𝓝 0) (𝓝 b) := by
    simpa only [zero_pow hd.ne', add_zero] using h.tendsto
  refine tendsto_nhdsWithin_iff.mpr ⟨hh.mono_left nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact fun e => pow_ne_zero _ ht (add_eq_left.mp e)

theorem ramified_germs {u v : ℂ → ℂ} {b c : ℂ}
    (hu : AnalyticAt ℂ u b) (hu₀ : u b = 0) (hu' : ¬∀ᶠ t in 𝓝 b, u t = 0)
    (hv : AnalyticAt ℂ v c) (hv₀ : v c = 0) (hv' : ¬∀ᶠ t in 𝓝 c, v t = 0) :
    ∃ d : ℕ, 0 < d ∧ ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = c ∧
      Tendsto f (𝓝[≠] 0) (𝓝[≠] c) ∧ ∀ᶠ t in 𝓝 0, u (b + t^d) = v (f t) := by
  obtain ⟨n, A, hn, hA, hA₀, hAu⟩ := factor_zero hu hu₀ hu'
  obtain ⟨d, B, hd, hB, hB₀, hBv⟩ := factor_zero hv hv₀ hv'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (A b / B c) hd
  have hze : z^d * B c = A b := (eq_div_iff hB₀).mp hz
  have hzn : z ≠ 0 := fun e => hA₀ (by rw [←hze, e, zero_pow hd.ne', zero_mul])
  let F := fun p : ℂ × ℂ => p.1^d * B (c + p.2^n * p.1) - A (b + p.2^d)
  have hF : AnalyticAt ℂ F (z, 0) := by
    have h₁ : AnalyticAt ℂ (fun p : ℂ × ℂ => c + p.2^n * p.1) (z, 0) :=
      analyticAt_const.add ((analyticAt_snd.fun_pow _).mul analyticAt_fst)
    have h₂ : AnalyticAt ℂ (fun p : ℂ × ℂ => b + p.2^d) (z, 0) :=
      analyticAt_const.add (analyticAt_snd.fun_pow _)
    exact ((analyticAt_fst.fun_pow d).mul (hB.comp_of_eq h₁ (by simp [hn.ne']))).sub
      (hA.comp_of_eq h₂ (by simp [hd.ne']))
  have he (s : ℂ) : F (s, 0) = s^d * B c - A b := by simp [F, hn.ne', hd.ne']
  have hD : HasDerivAt (fun s => F (s, 0)) (d * z^(d-1) * B c) z := by
    simp only [he]
    exact ((hasDerivAt_pow d z).mul_const (B c)).sub_const (A b)
  obtain ⟨g, hg, hg₀, hh⟩ := analytic_simple_root hF (by rw [he, hze, sub_self]) hD
    (mul_ne_zero (mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (pow_ne_zero _ hzn)) hB₀)
  let f := fun t : ℂ => c + t^n * g t
  have hf : AnalyticAt ℂ f 0 := analyticAt_const.add ((analyticAt_id.fun_pow n).mul hg)
  have hf₀ : f 0 = c := by simp [f, hn.ne']
  have hft : Tendsto f (𝓝 0) (𝓝 c) := by simpa only [hf₀] using hf.continuousAt.tendsto
  refine ⟨d, hd, f, hf, hf₀, ?_, ?_⟩
  · refine tendsto_nhdsWithin_iff.mpr ⟨hft.mono_left nhdsWithin_le_nhds, ?_⟩
    have hg' := hg.continuousAt.eventually_ne (hg₀.trans_ne hzn)
    filter_upwards [self_mem_nhdsWithin, hg'.filter_mono nhdsWithin_le_nhds] with t ht hgt
    exact fun e => mul_ne_zero (pow_ne_zero _ ht) hgt (add_eq_left.mp e)
  have hgt : Tendsto (fun t => (g t, t)) (𝓝 0) (𝓝 (z, 0)) := by
    simpa only [hg₀] using (hg.continuousAt.prodMk (continuousAt_id' _)).tendsto
  have hx : Tendsto (fun t : ℂ => b + t^d) (𝓝 0) (𝓝 b) := by
    simpa only [zero_pow hd.ne', add_zero] using
      (show ContinuousAt (fun t : ℂ => b + t^d) 0 by fun_prop).tendsto
  filter_upwards [hx.eventually hAu, hft.eventually hBv, hgt.eventually hh] with t hu hv he
  have e : (g t)^d * B (f t) = A (b+t^d) := sub_eq_zero.mp (he.mpr rfl)
  rw [hu, hv, ←e, add_sub_cancel_left, show f t - c = t^n * g t from add_sub_cancel_left _ _,
    mul_pow, ←pow_mul, ←pow_mul, Nat.mul_comm d n, mul_assoc]

end
end ZilberPink.ComplexGerms

/-! ## A ramified matching of two varying ternary rays -/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Matrix Coordinates Filter Function Set PathCover RiemannCover AffineLine PlaneVariation Rotation
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r r' : ℕ} {P P' : Finset ℂ} {W : Variation (model P) r} {U : Variation (model P') r'}
    {L : Block r} {T : Block r'} {v w : ℂ → Vec 3} {b : punctured P} {c : punctured P'}
    {R : RationalChange 3} {a : Fin 3 → ℤ} {H : Mat 3}

theorem Block.MovingGerm.null {i : Space P} {x : ℂ} (hv : L.MovingGerm W i v x) :
    ∀ᶠ t in 𝓝[≠] x, pairing L.Q (v t) (v t) = 0 := by
  obtain ⟨m, G, h⟩ := hv.2.2
  exact h.mono fun _ ht => ht.2.2.2.null.self_of_nhds

private theorem varies {i : Space P} {x : ℂ} (hv : L.MovingGerm W i v x)
    (hpol : Polarized 0 a T.Q H) (J : Indices a) (e : Vec 3 →ₗ[ℂ] Vec 3)
    (hinj : Injective e)
    (hn : ∀ᶠ t in 𝓝[≠] x, pairing T.Q (e (v t)) (e (v t)) = 0)
    (hp : ∀ᶠ t in 𝓝 x, component H J.i (e (v t)) ≠ 0) :
    ¬∀ᶠ t in 𝓝 x, component H J.j (e (v t)) / component H J.i (e (v t)) = 0 := by
  intro h
  have hh : ∀ᶠ t in 𝓝[≠] x, pairing T.Q (e (v t)) (e (v t)) = 0 ∧
      component H J.i (e (v t)) ≠ 0 ∧ component H J.j (e (v t)) = 0 := by
    filter_upwards [hn, (hp.and h).filter_mono nhdsWithin_le_nhds] with t ht hk
    exact ⟨ht, hk.1, (div_eq_zero_iff.mp hk.2).resolve_right hk.1⟩
  obtain ⟨m, G, hg⟩ := hv.2.2
  have ht : ∀ᶠ t in 𝓝[≠] x, t ≠ x := self_mem_nhdsWithin
  obtain ⟨t, hne, hm, hk⟩ := (ht.and (hg.and
    ((eventually_nhdsWithin_iff.mp hh).eventually_nhds.filter_mono nhdsWithin_le_nhds))).exists
  have hx := (eventually_ne_nhds hne).mp hk
  have h₀ := hx.self_of_nhds
  apply not_fixed hm.2.2.2
  filter_upwards [hx] with s hs
  obtain ⟨d, hd⟩ := same_ray J hpol h₀.1 hs.1 h₀.2.1 hs.2.1 (by rw [h₀.2.2, hs.2.2, mul_zero, zero_mul])
  exact ⟨d, hinj (hd.trans (map_smul e d (v s)).symm)⟩

theorem ramified_ray (hv : L.MovingGerm W (mark b) v b.val) (hw : T.MovingGerm U (mark c) w c.val)
    (hpol : Polarized 0 a T.Q H) (hshape : Shape a) (hpiece : w c.val ∈ piece a H 1)
    (hR : Cross.Similarity L.Q T.Q R) (hm : Cross.Match v w R.l b.val c.val) :
    ∃ d : ℕ, 0 < d ∧ ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = c.val ∧
      Tendsto f (𝓝[≠] 0) (𝓝[≠] c.val) ∧ ∀ᶠ t in 𝓝 0, Cross.Match v w R.l (b.val+t^d) (f t) := by
  obtain ⟨J⟩ := exists_indices hpol hshape
  obtain ⟨hp, hq, _⟩ := J.top hpol.basis hw.2.1 hpiece
  let p := component H J.i
  let q := component H J.j
  let e := R.l.mulVecLin
  let u := fun t => e (v t)
  obtain ⟨s, hs, he⟩ := hm.nonzero hv.2.1
  change u b.val = s • w c.val at he
  change p (w c.val) ≠ 0 at hp
  change q (w c.val) = 0 at hq
  have hp' : p (u b.val) ≠ 0 := by rw [he, map_smul]; exact mul_ne_zero hs hp
  have hq' : q (u b.val) = 0 := by rw [he, map_smul, hq, smul_zero]
  have hu : AnalyticAt ℂ u b.val := (e.toContinuousLinearMap.analyticAt _).comp hv.1
  have hinj : Injective e :=
    (show LeftInverse R.v.mulVec e from fun z => by
      change R.v.mulVec (R.l.mulVec z) = z
      rw [mulVec_mulVec, R.vl, one_mulVec]).injective
  obtain ⟨D, _, hD⟩ := hR
  have hn : ∀ᶠ t in 𝓝[≠] b.val, pairing T.Q (u t) (u t) = 0 :=
    hv.null.mono fun t ht => (hD (v t) (v t)).trans (by rw [ht, mul_zero])
  have hpu := (p.analyticAt _).comp hu
  have hpw := (p.analyticAt _).comp hw.1
  have h₁ := hpu.continuousAt.eventually_ne hp'
  have h₂ := hpw.continuousAt.eventually_ne hp
  let X := fun t => q (u t) / p (u t)
  let Y := fun t => q (w t) / p (w t)
  have hX : AnalyticAt ℂ X b.val := ((q.analyticAt _).comp hu).div hpu hp'
  have hY : AnalyticAt ℂ Y c.val := ((q.analyticAt _).comp hw.1).div hpw hp
  have hx := varies hv hpol J e hinj hn h₁
  have hy := varies hw hpol J LinearMap.id injective_id hw.null h₂
  obtain ⟨d, hd, f, hf, hf₀, hft, hh⟩ := ComplexGerms.ramified_germs
    hX (by simp only [X, hq', zero_div]) hx hY (by simp only [Y, hq, zero_div]) hy
  refine ⟨d, hd, f, hf, hf₀, hft, ?_⟩
  have ht := ComplexGerms.power_tendsto hd b.val
  have hk : ∀ᶠ t in 𝓝[≠] (0:ℂ), Cross.Match v w R.l (b.val+t^d) (f t) := by
    filter_upwards [ht.eventually hn, hft.eventually hw.null, hh.filter_mono nhdsWithin_le_nhds,
      (ht.mono_right nhdsWithin_le_nhds).eventually h₁, (hft.mono_right nhdsWithin_le_nhds).eventually h₂]
      with t ht hu he hp hq
    apply same_ray J hpol ht hu hp hq
    have hr := (div_eq_div_iff hp hq).mp he
    exact (mul_comm _ _).trans hr.symm
  filter_upwards [eventually_nhdsWithin_iff.mp hk] with t ht
  by_cases he : t = 0
  · simpa only [he, zero_pow hd.ne', add_zero, hf₀] using hm
  exact ht he

end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-!
## Polynomial matching at two possibly critical marks

Off the central parameter the two period lines are immersed and their
matches lie in countably many proper subvarieties of the product.
Substitution in their equations preserves nonvanishing, since the power
map is surjective over the complex numbers.
-/

namespace ZilberPink.Fuchsian.SpinSquare
open Matrix Coordinates Filter Function Set MvPolynomial PathCover RiemannCover AffineLine PlaneVariation
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Plane
variable {P Q : Finset ℂ} {b : ℂ} {d : ℕ}

private theorem power_curve_equation (hd : 0 < d) (C : Subvariety (Pair P Q)) (hC : C ≠ whole _) :
    ∃ q : Poly, q ≠ 0 ∧ ∀ t y z, z ∈ (C : Set (Pair P Q)) → coords z = ![b+t^d, y] → eval ![t, y] q = 0 := by
  obtain ⟨z, hz⟩ : ∃ z, z ∉ (C : Set (Pair P Q)) := by
    by_contra! he
    exact hC (SetLike.ext' (eq_univ_of_forall he))
  obtain ⟨p, hp, hp'⟩ := separate C.isClosed hz
  let u : Fin 2 → Poly := ![MvPolynomial.C b + X 0 ^ d, X 1]
  let q := bind₁ u p
  have he (t y : ℂ) : eval ![t, y] q = eval ![b+t^d, y] p := by
    change aeval ![t, y] (bind₁ u p) = aeval ![b+t^d, y] p
    rw [aeval_bind₁]
    have h : (fun i => aeval ![t, y] (u i)) = ![b+t^d, y] := by
      funext i
      fin_cases i <;> simp [u]
    rw [h]
  refine ⟨q, ?_, fun t y w hw e => ?_⟩
  · intro e
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (coord z.fst - b) hd
    apply hp'
    change eval ![coord z.fst, coord z.snd] p = 0
    rw [←show b+t^d = coord z.fst by rw [ht, add_sub_cancel], ←he, e, map_zero]
  rw [he, ←e]
  exact hp hw

theorem power_equation {S : Set (Subvariety (Pair P Q))} (hc : S.Countable)
    (hn : whole (Pair P Q) ∉ S) (hd : 0 < d) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (h : ∀ᶠ t in 𝓝[≠] 0, ∃ z ∈ locus S, coords z = ![b+t^d, f t]) :
    ∃ p : Poly, p ≠ 0 ∧ ∀ᶠ t in 𝓝 0, eval ![t, f t] p = 0 := by
  classical
  letI : Countable S := hc.to_subtype
  choose q hq eq using fun i : S => power_curve_equation (b:=b) hd i.val (fun e => hn (e ▸ i.property))
  let p : Option S → Poly := fun k => k.elim (X 0) q
  have hp (k) : p k ≠ 0 := by cases k <;> simp [p, hq]
  have he : ∀ᶠ t in 𝓝 0, ∃ k, eval ![t, f t] (p k) = 0 := by
    filter_upwards [eventually_nhdsWithin_iff.mp h] with t ht
    by_cases e : t = 0
    · exact ⟨none, by simp [p, e]⟩
    obtain ⟨z, hz, hh⟩ := ht e
    obtain ⟨C, hC, hz⟩ := mem_iUnion₂.mp hz
    exact ⟨some ⟨C, hC⟩, eq ⟨C, hC⟩ _ _ _ hz hh⟩
  obtain ⟨r, hr, ht⟩ := Metric.mem_nhds_iff.mp (hf.eventually_analyticAt.and he)
  let W := Metric.ball (0 : ℂ) r
  have ho : IsOpen W := Metric.isOpen_ball
  letI : BaireSpace W := ho.baireSpace
  letI : Nonempty W := ⟨⟨0, Metric.mem_ball_self hr⟩⟩
  let g := fun k t => eval ![t, f t] (p k)
  have hg (k) : AnalyticOnNhd ℂ (g k) W := by
    intro t h
    apply AnalyticAt.aeval_mvPolynomial (f := fun t => ![t, f t])
    intro i
    fin_cases i
    · exact analyticAt_id
    exact (ht h).1
  let T := fun k => {t : W | g k t = 0}
  have hT (k) : IsClosed (T k) :=
    isClosed_eq (continuousOn_iff_continuous_restrict.mp (hg k).continuousOn) continuous_const
  have he : ⋃ k, T k = univ := eq_univ_of_forall fun t => mem_iUnion.mpr (ht t.2).2
  obtain ⟨k, a, ha⟩ := nonempty_interior_of_iUnion_of_closed hT he
  have hb : ∀ᶠ t in 𝓝 a.val, g k t = 0 := by
    rw [←ho.nhdsWithin_eq a.2, ←eventually_nhds_subtype_iff W a]
    exact mem_interior_iff_mem_nhds.mp ha
  have hz := (hg k).eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (convex_ball _ _).isPreconnected a.2 hb
  exact ⟨p k, hp k, (ho.eventually_mem (Metric.mem_ball_self hr)).mono fun _ hy => hz hy⟩

end Plane

namespace Permuted

variable {r : ℕ} {P P' : Finset ℂ} {W : Variation (model P) r} {U : Variation (model P') r}
    {L T : Block r} {v w : ℂ → Vec 3} {b : punctured P} {c : punctured P'} {R : RationalChange 3}
    {a : Fin 3 → ℤ} {H : Mat 3}

theorem cross_graph_ramified (hw : W.weight = 0) (hu : U.weight = 0)
    (hA : L.MovingGerm W (mark b) v b.val) (hB : T.MovingGerm U (mark c) w c.val)
    (hpol : Polarized 0 a T.Q H) (hshape : Shape a) (hpiece : w c.val ∈ piece a H 1)
    (hR : Cross.Similarity L.Q T.Q R) (hm : Cross.Match v w R.l b.val c.val) :
    ∃ d : ℕ, 0 < d ∧ ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = c.val ∧
      Tendsto f (𝓝[≠] 0) (𝓝[≠] c.val) ∧
      (∀ᶠ t in 𝓝 0, Cross.Match v w R.l (b.val+t^d) (f t)) ∧
      ∃ q : PlaneBranch.Poly, (∀ᶠ t in 𝓝 0, eval ![t, f t] q = 0) ∧
        ∃ᶠ t in 𝓝 0, eval ![t, f t] (pderiv 1 q) ≠ 0 := by
  obtain ⟨d, hd, f, hf, hf₀, hft, hm'⟩ := ramified_ray hA hB hpol hshape hpiece hR hm
  refine ⟨d, hd, f, hf, hf₀, hft, hm', ?_⟩
  obtain ⟨m, H, h⟩ := hA.2.2
  obtain ⟨n, G, h'⟩ := hB.2.2
  have hgood : ∀ᶠ t in 𝓝[≠] b.val, ∀ᶠ y in 𝓝 t, L.Good W (mark b) m H v y := by
    filter_upwards [(eventually_nhdsWithin_iff.mp h).eventually_nhds.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with t ht hne
    exact (eventually_ne_nhds hne).mp ht
  let A := (ThreePointOptima.base P).product (ThreePointOptima.base P')
  obtain ⟨S, hS, hs, hc⟩ := countable_nonmaximal (A := A) (Cross.paired W U hw hu)
  have hh : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∃ z ∈ locus S, Plane.coords z = ![b.val+t^d, f t] := by
    filter_upwards [(ComplexGerms.power_tendsto hd b.val).eventually hgood,
      hft.eventually h', hm'.filter_mono nhdsWithin_le_nhds] with t ht hu' hm'
    refine ⟨⟨line P _, line P' _⟩, hc _ (not_max_between hw hu ht hu' hR hm'), ?_⟩
    simp only [Plane.coords, coord_line ht.self_of_nhds.1, coord_line hu'.1]
  obtain ⟨p, hp, he⟩ := Plane.power_equation (P:=P) (Q:=P') hS hs hd hf hh
  have he' : ∀ᶠ t in 𝓝 (0:ℂ), eval ![0+t, f t] p = 0 := by simpa only [zero_add] using he
  simpa only [zero_add] using Legendre.PlaneGraph.frequently_simple hp he'

end Permuted
end
end ZilberPink.Fuchsian.SpinSquare
