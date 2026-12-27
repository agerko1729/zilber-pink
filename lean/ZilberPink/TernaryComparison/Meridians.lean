import ZilberPink.DyadicPullLoop
import ZilberPink.GaloisMarkTransport
import ZilberPink.Monodromy.Rigidity
import ZilberPink.RationalCurves.Neat

/-!
# Meridian powers on punctured lines

A local factorization computes the image of a based meridian up to
conjugation. A cyclic substitution removes the finite-order part at
one place. The finite meridians generate without a test at infinity.
-/

/-! A logarithm along a loop in a punctured disk computes the power of a
positive meridian in the actual fundamental group. -/

namespace ZilberPink.RiemannCover
open PathCover Energy.Hermitian Inertia Set Path.Homotopic.Quotient
open scoped Topology
noncomputable section

def period : ℂ := 2 * (Real.pi:ℂ) * Complex.I

private def half (R : ℝ) : Set ℂ := {z | z.re < Real.log R}

private theorem mem_half {R : ℝ} (hR : 0 < R) (z : ℂ) :
    z ∈ half R ↔ ‖Complex.exp z‖ < R := by
  rw [Complex.norm_exp, ←Real.lt_log_iff_exp_lt hR]
  rfl

private def shift {R : ℝ} (n : ℕ) (w : half R) : half R :=
  ⟨w.val + n * period, by simpa only [half, mem_setOf_eq, Complex.add_re,
    show ((n:ℂ) * period).re = 0 by simp [period], add_zero] using w.property⟩

theorem around_log (p : ℂ) {r : ℝ} (hr : 0 < r) (t : ℝ) :
    around p r t = p + Complex.exp (Complex.log ((r:ℂ)*Complex.I) + t * period) := by
  rw [Complex.exp_add, Complex.exp_log (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') Complex.I_ne_zero)]
  unfold around period
  push_cast
  ring_nf

theorem meridian_of_log {P : Finset ℂ} {x y : punctured P} {p : ℂ} {R : ℝ} {n : ℕ}
    (hR : 0 < R) (hU : finiteEnd p R ⊆ punctured P) (η : Path x y) (γ : Path y y)
    (v : unitInterval → ℂ) (hv : Continuous v) (hγ : ∀ t, (γ t).val = p + Complex.exp (v t))
    (hu : ∀ t, ‖Complex.exp (v t)‖ < R) (he : v 1 = v 0 + n * period) :
    ∃ g : Loops x, Meridian (some p) g ∧ FundamentalGroup.fromPath (mk ((η.trans γ).trans η.symm)) = g^n := by
  let f : C(half R, punctured P) := ⟨fun w => ⟨p + Complex.exp w.val, hU (by
    change 0 < ‖_ - p‖ ∧ ‖_ - p‖ < R
    rw [add_sub_cancel_left]
    exact ⟨norm_pos_iff.mpr (Complex.exp_ne_zero _), (mem_half hR _).mp w.property⟩)⟩, by fun_prop⟩
  let u (t) : half R := ⟨v t, (mem_half hR _).mpr (hu t)⟩
  let q : Total x := ⟨y, mk η⟩
  let X := puncturedCover P x
  haveI : ContractibleSpace (half R) := (convex_halfSpace_re_lt _).contractibleSpace ⟨_, (u 0).property⟩
  haveI : LocPathConnectedSpace (half R) := (isOpen_lt Complex.continuous_re continuous_const).locPathConnectedSpace
  have hq : X.proj q = f (u 0) := Subtype.ext ((congrArg Subtype.val γ.source.symm).trans (hγ 0))
  obtain ⟨L, ⟨hL, hf⟩, _⟩ := X.cover.existsUnique_continuousMap_lifts f (u 0) q hq
  have hproj w : (L w).proj = f w := congrFun hf w
  have hshift (w : half R) : f (shift 1 w) = f w := by
    apply Subtype.ext
    change p + Complex.exp (w.val + (1:ℕ) * period) = p + Complex.exp w.val
    simp only [Nat.cast_one, one_mul, Complex.exp_add, period, Complex.exp_two_pi_mul_I, mul_one]
  obtain ⟨g, hg⟩ := deck_transitive (L (u 0)) (L (shift 1 (u 0))) (by rw [hproj, hproj, hshift])
  have ht : ∀ w, L (shift 1 w) = deck g (L w) := by
    have hc : Continuous (shift (R:=R) 1) := (continuous_subtype_val.add continuous_const).subtype_mk _
    have hh := X.cover.eq_of_comp_eq (L.continuous.comp hc) ((continuous_deck g).comp L.continuous)
      (funext fun w => (hproj _).trans ((hshift w).trans (hproj w).symm)) (u 0) hg.symm
    exact congrFun hh
  have ha (k : ℕ) (w : half R) : L (shift k w) = deck (g^k) (L w) := by
    induction k with
    | zero => rw [pow_zero, deck_one, show shift 0 w = w from Subtype.ext (by simp [shift])]
    | succ k ih =>
      have hh : shift (k+1) w = shift 1 (shift k w) := Subtype.ext (by simp [shift, add_mul, add_assoc])
      rw [hh, ht, ih, pow_succ, deck_mul]
  let r := R/2
  have hr : 0 < r := half_pos hR
  let a (t : unitInterval) := Complex.log ((r:ℂ)*Complex.I) + (t.val:ℂ) * period
  have har (t) : a t ∈ half R := by
    apply (mem_half hR _).mpr
    have hh := EndAngle.around_norm p hr t.val
    rw [around_log p hr, add_sub_cancel_left] at hh
    exact hh.trans_lt (half_lt_self hR)
  let b (t) : half R := ⟨a t, har t⟩
  have hb : Continuous b := by unfold b a; fun_prop
  let α : Path (L (b 0)) (deck g (L (b 0))) :=
    ⟨⟨_, L.continuous.comp hb⟩, rfl, by change L (b 1) = _; rw [←ht]; congr 1; exact Subtype.ext (by simp [b, a, shift])⟩
  refine ⟨g, ⟨R, r, hr, half_lt_self hR, hU, L (b 0), α, fun t => ?_⟩, ?_⟩
  · exact (congrArg Subtype.val (hproj (b t))).trans (around_log p hr _).symm
  let δ : Path q (deck (g^n) q) :=
    ⟨⟨L ∘ u, L.continuous.comp (show Continuous u from hv.subtype_mk _)⟩, hL, by change L (u 1) = _; rw [show u 1 = shift n (u 0) from Subtype.ext he, ha, hL]⟩
  have hd : δ.map continuous_proj = γ := Path.ext (funext fun t => (hproj (u t)).trans (Subtype.ext (hγ t).symm))
  have hh := path_eq X.cover q (deck (g^n) q) (mk δ)
  change mk (δ.map continuous_proj) = (mk η).symm.trans ((g^n).toPath.trans (mk η)) at hh
  change mk ((η.trans γ).trans η.symm) = (g^n).toPath
  have hj : mk γ = (mk η).symm.trans ((g^n).toPath.trans (mk η)) := by rw [←hd]; exact hh
  rw [mk_trans, mk_trans, mk_symm, hj, ←trans_assoc (mk η), trans_symm, refl_trans, trans_assoc, trans_symm, trans_refl]

end
end ZilberPink.RiemannCover

/-! A continuous map with a local zero of order n takes a meridian to
an n-th power. Away from the center the local unit is recovered by division. -/

namespace ZilberPink.RiemannCover
open PathCover Energy.Hermitian Inertia Set Path.Homotopic.Quotient Filter
open scoped Topology
noncomputable section

variable {P Q : Finset ℂ} {x : punctured P} {g : Loops x} {p q : ℂ} {n : ℕ}

private theorem small_circle (hg : Meridian (some p) g) {A : ℂ → Prop} (ha : ∀ᶠ z in 𝓝[≠] p, A z) :
    ∃ (r : ℝ) (y : punctured P) (η : Path x y) (γ : Path y y), 0 < r ∧
      (∀ t, (γ t).val = around p r t.val) ∧ (∀ t, A (γ t).val) ∧
      g = FundamentalGroup.fromPath (mk ((η.trans γ).trans η.symm)) := by
  obtain ⟨R, t, ht, hR, hU, hg⟩ := hg
  obtain ⟨D, hD, rfl⟩ := (EndAngle.finite_geometry p (ht.trans hR)).sheets_of_peripheral
    (punctured_rightDeck P x) hU ht (around_finite ht hR) hg
  obtain ⟨s, hs, hA⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp ha)
  obtain ⟨r, hr, hr'⟩ := exists_between (lt_min (ht.trans hR) hs)
  obtain ⟨y, η, γ, hγ, he⟩ := peripheralLoop_iff.mp (hD.peripheral hr (around_finite hr (lt_min_iff.mp hr').1))
  refine ⟨r, y, η, γ, hr, hγ, fun t => ?_, he⟩
  have h : dist (γ t).val p = r := by rw [dist_eq_norm, hγ, EndAngle.around_norm _ hr]
  exact hA (Metric.mem_ball.mpr (h.trans_lt (lt_min_iff.mp hr').2)) (dist_pos.mp (h.symm ▸ hr))

theorem maps_meridian (F : C(punctured P, punctured Q)) {u : ℂ → ℂ}
    (hn : 0 < n) (hu : ContinuousAt u p) (hu' : u p ≠ 0)
    (hf : ∀ᶠ z in 𝓝[≠] p, ∀ h : z ∈ punctured P, (F ⟨z, h⟩).val = q + (z-p)^n * u z)
    (hg : Meridian (some p) g) :
    ∃ w : Loops (F x), Meridian (some q) w ∧ FundamentalGroup.map F x g = w^n := by
  obtain ⟨_, R, s, hs, hR, hU, _⟩ := exists_meridian (F x) (some q)
  have hm : ∀ᶠ z in 𝓝 p, ‖(z-p)^n * u z‖ < R :=
    (((continuousAt_id.sub continuousAt_const).pow n).mul hu).norm.eventually_lt
      continuousAt_const (by simpa [hn.ne'] using hs.trans hR)
  have hd : ∀ᶠ z in 𝓝 p, u z / u p ∈ Complex.slitPlane :=
    (hu.div_const _).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp [hu']))
  obtain ⟨r, y, η, γ, hr, hγ, ha, rfl⟩ := small_circle hg (hf.and ((hm.and hd).filter_mono nhdsWithin_le_nhds))
  let z := fun t => (γ t).val
  let e := fun t : unitInterval => Complex.log ((r:ℂ)*Complex.I) + (t.val:ℂ) * period
  have he (t) : z t - p = Complex.exp (e t) := by rw [show z t = _ from hγ t, around_log p hr, add_sub_cancel_left]
  let δ := γ.map F.continuous
  have hδ (t) : (δ t).val = q + (z t - p)^n * u (z t) := (ha t).1 (γ t).property
  have hv : Continuous (u ∘ z) := by
    have hne (t) : (z t - p)^n ≠ 0 := by rw [he]; exact pow_ne_zero _ (Complex.exp_ne_zero _)
    have h (t) : (u ∘ z) t = ((δ t).val - q) / (z t - p)^n := by
      rw [hδ, add_sub_cancel_left, mul_div_cancel_left₀ _ (hne t)]; rfl
    rw [funext h]
    exact ((continuous_subtype_val.comp δ.continuous).sub continuous_const).div
      (((continuous_subtype_val.comp γ.continuous).sub continuous_const).pow n) hne
  let l := fun t => (n:ℂ) * e t + Complex.log (u p) + Complex.log (u (z t) / u p)
  have hl : Continuous l := by
    have he' : Continuous e := by unfold e; fun_prop
    exact ((continuous_const.mul he').add continuous_const).add
      ((hv.div_const _).clog fun t => (ha t).2.2)
  have hlog (t) : Complex.exp (l t) = (z t - p)^n * u (z t) := by
    rw [show l t = _ from rfl, Complex.exp_add, Complex.exp_add, Complex.exp_nat_mul, Complex.exp_log hu',
      Complex.exp_log (Complex.slitPlane_ne_zero (ha t).2.2), ←he, mul_assoc, mul_div_cancel₀ _ hu']
  have hperiod : l 1 = l 0 + n * period := by
    simp [l, e, z]
    ring
  obtain ⟨w, hw, hh⟩ := meridian_of_log (hs.trans hR) hU (η.map F.continuous) δ l hl
    (fun t => by rw [hδ, hlog]) (fun t => by rw [hlog]; exact (ha t).2.1) hperiod
  refine ⟨w, hw, ?_⟩
  change FundamentalGroup.fromPath (mk (((η.trans γ).trans η.symm).map F.continuous)) = _
  rw [Path.map_trans, Path.map_trans]
  exact hh

end
end ZilberPink.RiemannCover

namespace ZilberPink.Coordinates.AffineLine
open RiemannCover Inertia PathCover Filter
open scoped Topology
noncomputable section

theorem pullback_meridian {S T : Finset ℂ} {r : ℕ} (V : Variation (model T) r)
    {f : Space S → Space T} (hf : (model S).RegularInCharts (model T) f)
    {x : Space S} {g : (model S).Loops x} {p q : ℂ} {n : ℕ} {u : ℂ → ℂ}
    (hn : 0 < n) (hu : ContinuousAt u p) (hu' : u p ≠ 0)
    (he : ∀ᶠ z in 𝓝[≠] p, ∀ h : z ∉ S, coord (f (of z h)) = q + (z-p)^n * u z)
    (hg : Meridian (some p) (planeLoops x g)) :
    ∃ w : (model T).Loops (f x), Meridian (some q) (planeLoops (f x) w) ∧
      ((V.pullback hf).loopChange x g).l = (V.loopChange (f x) w).l^n := by
  let F : C(punctured S, punctured T) := ⟨_, (classicalLine T).symm.continuous.comp
    (hf.onPoints.continuous.comp (classicalLine S).continuous)⟩
  obtain ⟨w, hw, h⟩ := maps_meridian F hn hu hu' he hg
  obtain ⟨v, rfl⟩ := (planeLoops_bijective (f x)).2 w
  have hmap : FundamentalGroup.map F (planePoint x) (planeLoops x g) =
      planeLoops (f x) (hf.loops x g) := by
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    change FundamentalGroup.fromPath (.mk γ) = g at hγ
    subst g
    rfl
  have hv : hf.loops x g = v^n := by
    apply (planeLoops_bijective _).1
    rw [map_pow, ←hmap]
    exact h
  refine ⟨v, hw, ?_⟩
  rw [Variation.loopChange_left (A:=ThreePointOptima.base S), Variation.loopChange_left (A:=ThreePointOptima.base T),
    V.piMatrices_pullback]
  change V.piMatrices ((model T).point (f x)) (hf.loops x g) = _
  rw [hv, map_pow]

end
end ZilberPink.Coordinates.AffineLine

/-!
## Powers of peripheral monodromy on a punctured line

Test one positive meridian at one mark per place. Its power can be
unipotent up to a scalar. The moving adjoint then has unipotent
monodromy to that same power on every meridian at the place.
-/

namespace ZilberPink.RiemannCover.Inertia
open PathCover Path.Homotopic.Quotient Energy.Hermitian
noncomputable section

variable {P : Finset ℂ} {x y : punctured P} {g : Loops x}

private theorem change_circle {p : ℂ} {r : ℝ} (η : Path x y)
    (h : PeripheralLoop (puncturedCover P x) p r g) :
    PeripheralLoop (puncturedCover P y) p r (changeLoops η g) := by
  obtain ⟨w, δ, γ, hγ, he⟩ := peripheralLoop_iff.mp h
  refine peripheralLoop_iff.mpr ⟨w, η.symm.trans δ, γ, hγ, ?_⟩
  change (mk η.symm).trans (g.toPath.trans (mk η)) = _
  rw [he, Path.trans_symm, Path.symm_symm]
  simp only [mk_trans, trans_assoc]

theorem Meridian.changeLoops {b : Place} (h : Meridian b g) (η : Path x y) :
    Meridian b (changeLoops η g) := by
  cases b <;> obtain ⟨R, r, h₁, h₂, h₃, h₄⟩ := h <;>
    exact ⟨R, r, h₁, h₂, h₃, change_circle η h₄⟩

end
end ZilberPink.RiemannCover.Inertia

namespace ZilberPink.Coordinates.AffineLine
open PathCover RiemannCover RiemannCover.Inertia Path.Homotopic.Quotient
open private moving_unipotent from ZilberPink.Monodromy.Rigidity
noncomputable section

variable {P : Finset ℂ} {r : ℕ} (V : Variation (model P) r)

private theorem power_conj {A : Mat r} {n : ℕ} (h : IsNilpotent (A ^ n - 1)) (e : RationalChange r) :
    IsNilpotent ((e.act A) ^ n - 1) := by
  let F : Mat r →* Mat r := ⟨⟨e.act, e.act_one⟩, e.act_mul⟩
  have he (B : Mat r) (k : ℕ) : e.act (B ^ k) = (e.act B) ^ k := map_pow F B k
  have hs (B : Mat r) : e.act (B - 1) = e.act B - 1 := by
    simp [RationalChange.act, mul_sub, sub_mul, e.lv]
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  rw [←he, ←hs, ←he, hk]
  simp [RationalChange.act]

private theorem power_change {x y : punctured P} (η : Path x y) {g : Loops x} {n : ℕ}
    (h : IsNilpotent ((V.loopMatrices (classicalLine P) x g) ^ n - 1)) :
    IsNilpotent ((V.loopMatrices (classicalLine P) y (changeLoops η g)) ^ n - 1) := by
  obtain ⟨γ, hγ⟩ := mk_surjective g.toPath
  change FundamentalGroup.fromPath (mk γ) = g at hγ
  subst g
  let e := classicalLine P
  change IsNilpotent ((V.transportChange ((η.symm.trans (γ.trans η)).map e.continuous)).l ^ n - 1)
  rw [Path.map_trans, Path.map_trans, ←Path.map_symm, V.transportChange_trans_mul,
    V.transportChange_trans_mul, V.transportChange_symm]
  exact power_conj h (V.transportChange (η.map e.continuous))

private theorem plane_matrix (z : Space P) (g : (model P).Loops z) :
    V.loopMatrices (classicalLine P) (planePoint z) (planeLoops z g) = (V.loopChange z g).l := by
  obtain ⟨γ, hγ⟩ := mk_surjective g.toPath
  change FundamentalGroup.fromPath (mk γ) = g at hγ
  subst g
  rfl

variable {z x : Space P} {b : Place} {g : (model P).Loops z} {t : (model P).Loops x} {n : ℕ}

/-- No bound on the rank or on the exponent is needed. Includes infinity. -/
theorem meridian_power_transfer (hg : Meridian b (planeLoops z g))
    (hu : IsNilpotent ((V.loopChange z g).l ^ n - 1)) (ht : Meridian b (planeLoops x t)) :
    IsNilpotent ((V.loopChange x t).l ^ n - 1) := by
  letI := pathConnected_punctured P
  let η := PathConnectedSpace.somePath (planePoint z) (planePoint x)
  obtain ⟨a, ha⟩ := MeridianOrbit.same_place ht (hg.changeLoops η)
  obtain ⟨γ, hγ⟩ := mk_surjective a.toPath
  change FundamentalGroup.fromPath (mk γ) = a at hγ
  subst a
  rw [←plane_matrix V z g] at hu
  rw [←plane_matrix V x t, ha]
  exact power_change V γ (power_change V η hu)

variable {V} (D : V.MonodromySplit (smooth P) z)

/-- The scalar disappears in the adjoint action. -/
theorem moving_meridian_projective_power (hg : Meridian b (planeLoops z g))
    {c : ℂ} (hc : c ≠ 0) (hu : IsNilpotent (c • (V.loopChange z g).l ^ n - 1))
    (ht : Meridian b (planeLoops x t)) :
    IsNilpotent ((D.moving.variation.loopChange x t).l ^ n - 1) := by
  apply meridian_power_transfer D.moving.variation hg _ ht
  rw [←plane_matrix, ←map_pow] at hu ⊢
  exact moving_unipotent D hc hu

theorem moving_meridian_power (hg : Meridian b (planeLoops z g))
    (hu : IsNilpotent ((V.loopChange z g).l ^ n - 1)) (ht : Meridian b (planeLoops x t)) :
    IsNilpotent ((D.moving.variation.loopChange x t).l ^ n - 1) :=
  moving_meridian_projective_power D hg one_ne_zero (by rwa [one_smul]) ht

end
end ZilberPink.Coordinates.AffineLine

/-! The power substitution on the punctured line, centered at an arbitrary
finite value b. When b is deleted the substitution is unramified. -/

namespace ZilberPink.Coordinates.AffineLine
open RiemannCover Inertia Function Filter Set
open scoped Topology
noncomputable section

variable (T : Finset ℂ) (b : ℂ) {n : ℕ}

def cyclicSource (n : ℕ) : Finset ℂ :=
  T.biUnion (fun t => (Polynomial.X^n - Polynomial.C (t-b)).roots.toFinset)

theorem mem_cyclicSource (hn : 0 < n) (t : ℂ) : t ∈ cyclicSource T b n ↔ b + t^n ∈ T := by
  have h (u : ℂ) := (Polynomial.monic_X_pow_sub_C u hn.ne').ne_zero
  simp only [cyclicSource, Finset.mem_biUnion, Multiset.mem_toFinset, Polynomial.mem_roots (h _),
    Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
    sub_eq_zero, eq_sub_iff_add_eq', exists_eq_right']

theorem cyclic_algebraic (hn : 0 < n) (hb : IsAlgebraic ℚ b) (hT : ∀ t ∈ T, IsAlgebraic ℚ t) :
    ∀ t ∈ cyclicSource T b n, IsAlgebraic ℚ t := by
  intro t ht
  apply IsAlgebraic.of_pow hn
  simpa only [add_sub_cancel_left] using ((hT _ ((mem_cyclicSource T b hn t).mp ht)).isIntegral.sub hb.isIntegral).isAlgebraic

def cyclicMap (hn : 0 < n) (x : Space (cyclicSource T b n)) : Space T :=
  of (b + coord x ^ n) ((mem_cyclicSource T b hn _).not.mp (coord_notMem x))

@[simp] theorem cyclic_coord (hn : 0 < n) (x) : coord (cyclicMap T b hn x) = b + coord x ^ n := rfl

theorem cyclic_surjective (hn : 0 < n) : Surjective (cyclicMap T b hn) := by
  intro y
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq (coord y - b) hn
  have he : b + t^n = coord y := by rw [ht, add_sub_cancel]
  have h : t ∉ cyclicSource T b n := by rw [mem_cyclicSource T b hn, he]; exact coord_notMem y
  exact ⟨of t h, coord_injective he⟩

theorem cyclic_regular (hn : 0 < n) :
    (model (cyclicSource T b n)).RegularInCharts (model T) (cyclicMap T b hn) := by
  let e : Fuchsian.LineSubstitution (cyclicSource T b n) T :=
    ⟨Polynomial.C b + Polynomial.X^n, 1, by simp, fun z hz => by simpa using (mem_cyclicSource T b hn z).not.mp hz⟩
  have h : e.onModel = cyclicMap T b hn := by
    funext x
    apply coord_injective
    simp [e, Fuchsian.LineSubstitution.onModel, Fuchsian.LineSubstitution.value]
  rw [←h]
  exact e.regular

variable {T} {r : ℕ}

private theorem unipotent_conj (g a : RationalChange r) (h : IsNilpotent (a.l - 1)) :
    IsNilpotent ((g*a*g⁻¹).l - 1) := by
  have he : SemiconjBy g.l (a.l-1) ((g*a*g⁻¹).l-1) := by
    change g.l * (a.l-1) = (g.l*a.l*g.v-1)*g.l
    simp [mul_sub, sub_mul, mul_assoc, g.vl]
  obtain ⟨m, hm⟩ := h
  refine ⟨m, ?_⟩
  have hh := congrArg (· * g.v) (he.pow_right m).eq
  simpa only [hm, mul_zero, zero_mul, mul_assoc, g.lv, mul_one] using hh.symm

theorem unipotent_same_place (V : Variation (model T) r) {x : Space T} {a : Place} {g w : (model T).Loops x}
    (hg : Meridian a (planeLoops x g)) (hw : Meridian a (planeLoops x w))
    (h : IsNilpotent ((V.loopChange x g).l ^ n - 1)) : IsNilpotent ((V.loopChange x w).l ^ n - 1) := by
  obtain ⟨v, hv⟩ := MeridianOrbit.same_place hw hg
  obtain ⟨k, rfl⟩ := (planeLoops_bijective x).2 v
  have he : w = k * g * k⁻¹ := (planeLoops_bijective x).1 (by rw [map_mul, map_mul, map_inv]; exact hv)
  rw [he, map_mul, map_mul, map_inv, ←RationalChange.pow_l, conj_pow]
  exact unipotent_conj _ _ (by rwa [RationalChange.pow_l])

theorem unipotent_of_finite_meridians (V : Variation (model T) r) (x : Space T)
    (h : ∀ p ∈ T, ∀ g, Meridian (some p) (planeLoops x g) → IsNilpotent ((V.loopChange x g).l - 1)) :
    V.UnipotentGenerators x := by
  obtain ⟨c⟩ := Scott.exists_meridianCircuit (planePoint x)
  obtain ⟨k, hk⟩ : none ∈ range c.place := by rw [c.places]; exact mem_insert _ _
  refine ⟨_, V.closure_meridians_except c k, ?_⟩
  rintro _ ⟨i, hi, rfl⟩
  have hh := mem_range_self (f:=c.place) i
  rw [c.places] at hh
  rcases hh with he|⟨t, ht, he⟩
  · exact (hi (c.distinct (he.trans hk.symm))).elim
  exact h t ht _ (he.symm ▸ circuitLoop_meridian c i)

theorem cyclic_unipotent (V : Variation (model T) r) (x : Space T) (b : ℂ)
    (h : ∀ p ∈ T, p ≠ b → ∀ g, Meridian (some p) (planeLoops x g) → IsNilpotent ((V.loopChange x g).l - 1)) :
    ∃ (n : ℕ) (hn : 0 < n) (y : Space (cyclicSource T b n)), cyclicMap T b hn y = x ∧
      (V.pullback (cyclic_regular T b hn)).UnipotentGenerators y := by
  obtain ⟨a, ha⟩ := exists_model_meridian x (some b)
  obtain ⟨n, hn, he⟩ := quasiUnipotent_meridian V ha
  obtain ⟨y, rfl⟩ := cyclic_surjective T b hn x
  let hf := cyclic_regular T b hn
  refine ⟨n, hn, y, rfl, unipotent_of_finite_meridians _ y ?_⟩
  intro p hp g hg
  by_cases hz : p = 0
  · subst p
    obtain ⟨w, hw, hw'⟩ := pullback_meridian (q:=b) (u:=fun _ => 1) V hf hn continuousAt_const one_ne_zero
      (Eventually.of_forall (by simp)) hg
    rw [hw']
    exact unipotent_same_place V ha hw ⟨r, he⟩
  let u := dslope (fun t : ℂ => t^n) p
  have hu : ContinuousAt u p := continuousAt_dslope_same.mpr (hasDerivAt_pow n p).differentiableAt
  have hu' : u p ≠ 0 := by
    unfold u
    rw [dslope_same, (hasDerivAt_pow n p).deriv]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (pow_ne_zero _ hz)
  have heq (t : ℂ) (ht : t ∉ cyclicSource T b n) : coord (cyclicMap T b hn (of t ht)) =
      (b + p^n) + (t-p)^1 * u t := by
    unfold u
    rw [cyclic_coord, coord_of, pow_one, ←smul_eq_mul, sub_smul_dslope]
    abel
  obtain ⟨w, hw, hw'⟩ := pullback_meridian V hf Nat.zero_lt_one hu hu' (Eventually.of_forall heq) hg
  rw [hw', pow_one]
  exact h _ ((mem_cyclicSource T b hn p).mp hp) (by simp [hz]) _ hw

/-- Only the other finite punctures require a unipotence hypothesis. -/
theorem exists_unipotent_pullback (V : Variation (model T) r) (b : ℂ)
    (h : ∀ (x : Space T) (p : ℂ), p ∈ T → p ≠ b → ∀ g, Meridian (some p) (planeLoops x g) →
      IsNilpotent ((V.loopChange x g).l - 1)) :
    ∃ (S : Finset ℂ) (f : Space S → Space T) (hf : (model S).RegularInCharts (model T) f),
      Surjective f ∧ ∃ y, (V.pullback hf).UnipotentGenerators y := by
  obtain ⟨x⟩ := (inferInstance : Nonempty (Space T))
  obtain ⟨n, hn, y, _, hy⟩ := cyclic_unipotent V x b (h x)
  exact ⟨_, _, cyclic_regular T b hn, cyclic_surjective T b hn, y, hy⟩

end
end ZilberPink.Coordinates.AffineLine
