import ZilberPink.HodgeHeight.LoopTransfer
import ZilberPink.HodgeHeight.Index
import ZilberPink.HodgeHeight.ProjectorSpan
import ZilberPink.HiggsGermEnd
import ZilberPink.HodgeHeight.Orders
import ZilberPink.EAClasses
import ZilberPink.Slicing.Count

/-!
# Uniform transfer of trace discriminants on a fixed base

When End(End(V)) has full Lie monodromy, its loop span contains
the fiber commutant projector. This lets one compare full orders
without requiring an integral intertwiner of local systems.
-/

namespace ZilberPink.Coordinates.Variation

open Matrix Set EndHodge HodgeCommutant GradingProjector
noncomputable section
variable {B : ModelObj} {r : ℕ} {V W : Variation B.M r} {x z : B.X}

private theorem end_group (V : Variation B.M r) (x : B.X) :
    action '' V.markedGroup x x = V.endomorphisms.markedGroup x x :=
  image_pointGroup V.weight V.label (V.polarized x x (V.covers x)).basis

private theorem double_group (V : Variation B.M r) (x : B.X) :
    (fun g => action (action g)) '' V.markedGroup x x =
      V.endomorphisms.endomorphisms.markedGroup x x := by
  rw [←end_group V.endomorphisms, ←end_group V, image_image]

private theorem group_span_le (h : V.FullMonodromyLie B.smooth z) (x : B.X) :
    Submodule.span ℂ (V.markedGroup x x) ≤ V.loopSpan x := by
  exact Submodule.span_le.mpr ((pointGroup_le _ _ _ (V.rational_algebraicMonodromy x)
    (h.torus_le_at x)).trans (V.algebraicMonodromy_le_loopSpan x))

/-- The target can be a single polarized Hodge structure. The comparison
on the double endomorphism space must conjugate the point groups and send
the source loops to integral matrices. No target variation is needed. -/
theorem uniform_discriminant_of_loops (B : ModelObj) (r : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (V : Variation B.M r) (z : B.X),
      V.endomorphisms.endomorphisms.FullMonodromyLie B.smooth z →
      ∀ (x : B.X) {w a Q F}, Polarized w a Q F → ∀ e : RationalChange (r*r*(r*r)),
      e.act '' V.endomorphisms.endomorphisms.markedGroup x x =
        (fun g => action (action g)) '' pointGroup w a F →
      (∀ γ : Path (B.M.point x) (B.M.point x),
        FixedSpan.Integral (e.act (V.endomorphisms.endomorphisms.transportChange γ).l)) →
      discriminant (pointGroup w a F) ∣ (C * V.endDiscriminant x) ^ (r*r*(r*r)) := by
  obtain ⟨c, hc, ht⟩ := uniform_loop_transfer B (r*r*(r*r))
  refine ⟨c.natAbs, Int.natAbs_pos.mpr hc, ?_⟩
  intro V z hV x w a Q F hF e he hi
  have hB := V.polarized x x (V.covers x)
  obtain ⟨P⟩ := exists_commutant_projector hB
  obtain ⟨P'⟩ := exists_commutant_projector hF
  obtain ⟨d, _, hd, hp⟩ := discriminant_clears hB P
  let U := V.endomorphisms.endomorphisms
  have hspan : P.val ∈ U.loopSpan x := by
    apply group_span_le hV x
    rw [←double_group]
    exact projector_mem_span hB P
  let f := sandwich e.l e.v
  have hb := ht U x _ f hi _ ((U.loopSpan x).smul_mem (d : ℂ) hspan) hp
  rw [←double_group] at he
  have hP : f P.val = P'.val := HodgeCommutant.projector_transport hB hF P P' e he
  rw [map_smul, hP, smul_smul, ←Int.cast_mul] at hb
  have h := discriminant_dvd hF P' hb
  rw [Int.natAbs_mul, hd] at h
  exact h

private theorem conjugate_end_group (e : RationalChange r)
    (h : e.act '' V.markedGroup x x = W.markedGroup x x) :
    e.endChange.act '' V.endomorphisms.markedGroup x x = W.endomorphisms.markedGroup x x := by
  rw [←end_group V, ←end_group W, ←h, image_image, image_image]
  congr 1
  funext T
  simp only [RationalChange.act, action_mul]
  rfl

private theorem integral_end_loops (J : V.RationalTransportIso W) (γ : Path (B.M.point x) (B.M.point x)) :
    FixedSpan.Integral ((J.change x).endChange.act (V.endomorphisms.transportChange γ).l) := by
  have he : (J.change x).act (V.transportChange γ).l = (W.transportChange γ).l :=
    congrArg RationalChange.l (mul_inv_eq_iff_eq_mul.mpr (J.path γ))
  have h : (J.change x).endChange.act (V.endomorphisms.transportChange γ).l =
      (W.endomorphisms.transportChange γ).l := by
    rw [end_transport, end_transport, ←he, RationalChange.act, RationalChange.act, action_mul, action_mul]
    rfl
  rw [h]
  exact (W.endomorphisms.transportChange_integral γ).1

/-- Full monodromy and the rational transport comparison are only required
on the endomorphism systems. The original weights need not agree. -/
theorem uniform_endDiscriminant_transfer (B : ModelObj) (r : ℕ) :
    ∃ C : ℕ, 0 < C ∧ ∀ (V W : Variation B.M r) (z : B.X), V.endomorphisms.FullMonodromyLie B.smooth z →
      ∀ (J : V.endomorphisms.RationalTransportIso W.endomorphisms) (x : B.X),
      (J.change x).act '' V.endomorphisms.markedGroup x x = W.endomorphisms.markedGroup x x →
      W.endDiscriminant x ∣ (C * V.endDiscriminant x) ^ (r*r*(r*r)) := by
  obtain ⟨C, hC, ht⟩ := uniform_discriminant_of_loops B r
  refine ⟨C, hC, fun V W z h J x hg => ht V z h.endomorphisms x
    (W.polarized x x (W.covers x)) (J.change x).endChange ?_ (integral_end_loops J)⟩
  exact (conjugate_end_group _ hg).trans (double_group W x).symm

end
end ZilberPink.Coordinates.Variation

/-!
# Uniform finiteness on a fixed base

Assume that the variation on End(V) has full infinitesimal
monodromy. At fixed rank, special and optimal subvarieties of
bounded generic discriminant then range over a finite set even
as V, its weight and its polarization change. For divisors of
orbit loss at least two, the count grows more slowly than any
positive power of the discriminant cutoff.
-/

namespace ZilberPink.Coordinates.Variation

open Set
noncomputable section

variable {B : ModelObj} {r : ℕ} {V W : Variation B.M r}

private theorem point_rank_of_splitting (hv : V.weight = W.weight) (x : B.X)
    (e : RationalChange r)
    (h : ∀ p, e.l.mulVec '' piece V.label (V.H x x) p = piece W.label (W.H x x) p) :
    V.pointOrbitRank x = W.pointOrbitRank x := by
  have ht := e.step_image (V.polarized x x (V.covers x)).basis (W.polarized x x (W.covers x)).basis h
  unfold pointOrbitRank pointLieSpace
  rw [←orbitRank_eq_filtered, ←orbitRank_eq_filtered, hv]
  apply congrArg (fun p => (maxRank r p : ℤ))
  exact funext fun _ => propext (e.domain_rank h ht)

/-- Test at any point of maximal group dimension on the subvariety. -/
def boundedDiscriminant (V : Variation B.M r) (D : ℕ) : Set (Subvariety B.X) :=
  {Y | ∃ x ∈ (Y : Set B.X), V.dimPointLie x = V.data.g Y ∧ V.endDiscriminant x ≤ D}

/-- Finitely many representatives control the domain dimensions and
intrinsic heights. The discriminant is taken on the original lattice. -/
private theorem representatives (B : ModelObj) (r : ℕ) :
    ∃ (L : Set (Variation B.M r)) (K e : ℕ), L.Finite ∧ 0 < K ∧ 0 < e ∧
      ∀ (V : Variation B.M r) (z : B.X), V.endomorphisms.FullMonodromyLie B.smooth z →
        ∃ W ∈ L, (∀ Y, V.data.a Y = W.data.a Y) ∧
          ∀ (Y : Subvariety B.X) (x : B.X), x ∈ (Y : Set B.X) → V.dimPointLie x = V.data.g Y →
            W.intrinsicHeight Y ≤ K*(V.endDiscriminant x)^e := by
  let t : B.X := Classical.choice inferInstance
  let S := {V : Variation B.M r | V.endomorphisms.FullMonodromyLie B.smooth t}
  let f := fun V : ↥S => V.val.endomorphisms.pointedCharacter (Homeomorph.refl _) (B.M.point t)
  have hs : (range f).Finite := (B.M.finite_VHS_characters B.smooth (r*r) (B.M.point t)).subset
    (by rintro _ ⟨V, rfl⟩; exact ⟨V.val.endomorphisms, rfl⟩)
  letI := hs.to_subtype
  choose rep hrep using fun i : range f => i.property
  obtain ⟨C, hC, h⟩ := uniform_endDiscriminant_transfer B r
  choose A a hA using fun i : range f => (rep i).val.intrinsicHeight_le_discriminant (M := B)
  let n := r*r*(r*r)
  obtain ⟨K, hK⟩ := Finite.exists_le (fun i => A i*C^(n*a i))
  obtain ⟨e, he⟩ := Finite.exists_le (fun i => n*a i)
  refine ⟨range fun i => (rep i).val, K+1, e+1, finite_range _, by omega, by omega, fun V z hf => ?_⟩
  let i : range f := ⟨_, mem_range_self (⟨V, hf.at_point t⟩ : ↥S)⟩
  let W := (rep i).val
  obtain ⟨J, hJ⟩ := V.endomorphisms.exists_hodgeIdentification_of_loop_trace W.endomorphisms t B.smooth
    rfl rfl (hf.at_point t) (rep i).property
    (V.endomorphisms.path_trace_of_pointed W.endomorphisms (Homeomorph.refl _) (B.M.point t) (hrep i).symm)
  have hr (u) : V.pointOrbitRank u = W.pointOrbitRank u := by
    letI := B.M.t1
    rw [←V.domain_point, ←W.domain_point, ←V.endomorphisms_orbit, ←W.endomorphisms_orbit,
      V.endomorphisms.domain_point, W.endomorphisms.domain_point]
    exact point_rank_of_splitting (B := B) (V:=V.endomorphisms) (W:=W.endomorphisms) rfl u (J.change u) (hJ u)
  have ha (Z) : V.data.a Z = W.data.a Z := by
    have hh := V.domain_isGreatest Z
    rw [funext hr] at hh
    exact hh.unique (W.domain_isGreatest Z)
  refine ⟨W, mem_range_self i, ha, fun Y x hx hg => ?_⟩
  have hwg : W.dimPointLie x = W.data.g Y := W.group_of_max_orbit_smooth B.smooth hx
    ((hr x).symm.trans ((V.orbit_of_max_group_smooth B.smooth hx hg).trans (ha Y)))
  have hgrp : (J.change x).act '' V.endomorphisms.markedGroup x x = W.endomorphisms.markedGroup x x :=
    (J.change x).pointGroup_eq (hJ x)
  obtain ⟨_, _, hV⟩ := V.intrinsicHeight_le_discriminant (M := B)
  have hp : 0 < V.endDiscriminant x := (hV hx hg).1
  have hd : W.endDiscriminant x ≤ (C*V.endDiscriminant x)^n :=
    Nat.le_of_dvd (by positivity) (h V W z hf J x hgrp)
  calc
    _ ≤ A i*(W.endDiscriminant x)^a i := (hA i hx hwg).2
    _ ≤ A i*((C*V.endDiscriminant x)^n)^a i := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _)
    _ = (A i*C^(n*a i))*(V.endDiscriminant x)^(n*a i) := by rw [←pow_mul, mul_pow, mul_assoc (A i)]
    _ ≤ _ := Nat.mul_le_mul ((hK i).trans (Nat.le_succ _))
      (Nat.pow_le_pow_right hp ((he i).trans (Nat.le_succ _)))

/-- One finite set works simultaneously for all variations V of rank r
with full infinitesimal monodromy on End(V). The discriminant is
computed for V itself. -/
theorem finite_full_monodromy_discriminant (B : ModelObj) (r D : ℕ) {A : Set B.X} (hA : IsClosed A) :
    {Y | ∃ (V : Variation B.M r) (z : B.X), V.endomorphisms.FullMonodromyLie B.smooth z ∧
      Y ∈ V.data.special ∪ optima V.data.e (inside A) ∧ Y ∈ V.boundedDiscriminant (B := B) D}.Finite := by
  obtain ⟨S, K, e, hS, _, _, h⟩ := representatives B r
  letI := hS.to_subtype
  let H := K*D^e
  apply (finite_iUnion fun W : S =>
    (W.val.finite_special_height B.smooth H).union (W.val.finite_optima_height B.smooth hA H)).subset
  rintro Y ⟨V, z, hf, hy, x, hx, hg, hd⟩
  obtain ⟨W, hw, ha, hh⟩ := h V z hf
  have hsp := V.special_eq_of_orbit_shift B.smooth (c:=0) (fun Z => (ha Z).trans (add_zero _).symm)
  have hdef : V.data.e = W.data.e := funext fun Z => congrArg (· - sdim Z) (ha Z)
  rw [hsp, hdef] at hy
  have ht : W.intrinsicHeight Y ≤ H := (hh Y x hx hg).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _))
  exact mem_iUnion.mpr ⟨⟨W, hw⟩, hy.imp (fun h => ⟨h, ht⟩) (fun h => ⟨h, ht⟩)⟩

/-- A fixed ring finite over ℤ may surject onto the order in any
of the allowed variations. -/
theorem finite_full_monodromy_orderQuotients (B : ModelObj) (r : ℕ) (R : Type*) [Ring R] [Module.Finite ℤ R]
    {A : Set B.X} (hA : IsClosed A) :
    {Y | ∃ (V : Variation B.M r) (z : B.X), V.endomorphisms.FullMonodromyLie B.smooth z ∧
      Y ∈ V.data.special ∪ optima V.data.e (inside A) ∧ Y ∈ V.orderQuotients (M := B) R}.Finite := by
  obtain ⟨D, hD⟩ := HodgeCommutant.discriminant_bound_of_quotient R r
  apply (finite_full_monodromy_discriminant B r D hA).subset
  rintro Y ⟨V, z, hf, hy, x, hx, hg, hr⟩
  exact ⟨V, z, hf, hy, x, hx, hg, hD _ hr⟩

/-- Divisors losing at least two dimensions of the Hodge domain,
counted once even if they occur for several variations. -/
def fullMonodromyDivisors (B : ModelObj) (r : ℕ) (D : ℝ) : Set (Subvariety B.X) :=
  {Y | ∃ (V : Variation B.M r) (z : B.X), V.endomorphisms.FullMonodromyLie B.smooth z ∧
    Y ∈ Slicing.lossTwo (B := B) V ∧ Y ∈ V.boundedDiscriminant (B := B) ⌊D⌋₊}

/-- The constant depends on the base, rank and exponent only. -/
theorem count_full_monodromy_divisors (B : ModelObj) (r : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ D : ℝ, 1 ≤ D →
      (fullMonodromyDivisors B r D).Finite ∧ ((fullMonodromyDivisors B r D).ncard:ℝ) ≤ C*D^ε := by
  classical
  obtain ⟨S, K, e, hS, hK, he, h⟩ := representatives B r
  letI := hS.fintype
  let η := ε/(e:ℝ)
  have hη : 0 < η := div_pos hε (Nat.cast_pos.mpr he)
  choose C hC hc using fun W : S => Slicing.count_intrinsic (B := B) W.val η hη
  have hs : 0 ≤ ∑ W, C W := Finset.sum_nonneg fun W _ => (hC W).le
  refine ⟨((∑ W, C W)+1)*(K:ℝ)^η, by positivity, fun D hD => ?_⟩
  let H := (K:ℝ)*D^e
  have hH : 1 ≤ H := one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hK) (one_le_pow₀ hD)
  let T := fun W : S => {Y ∈ Slicing.lossTwo (B := B) W.val | (W.val.intrinsicHeight Y:ℝ) ≤ H}
  have ht : (⋃ W, T W).Finite := finite_iUnion fun W => (hc W H hH).1
  have hu : fullMonodromyDivisors B r D ⊆ ⋃ W, T W := by
    rintro Y ⟨V, z, hf, ⟨hy, hl⟩, x, hx, hg, hd⟩
    obtain ⟨W, hw, ha, hh⟩ := h V z hf
    rw [ha Y, ha (whole B.X)] at hl
    refine mem_iUnion.mpr ⟨⟨W, hw⟩, ⟨hy, hl⟩, ?_⟩
    have hd' : (V.endDiscriminant x:ℝ) ≤ D :=
      (Nat.cast_le.mpr hd).trans (Nat.floor_le (zero_le_one.trans hD))
    calc
      _ ≤ (K:ℝ)*(V.endDiscriminant x:ℝ)^e := by exact_mod_cast hh Y x hx hg
      _ ≤ H := by unfold H; gcongr
  refine ⟨ht.subset hu, ?_⟩
  have hn := (ncard_le_ncard hu ht).trans (ncard_iUnion_le_of_fintype T)
  calc
    _ ≤ ∑ W, ((T W).ncard:ℝ) := by exact_mod_cast hn
    _ ≤ ∑ W, C W*H^η := Finset.sum_le_sum fun W _ => (hc W H hH).2
    _ ≤ ((∑ W, C W)+1)*H^η := by rw [←Finset.sum_mul]; exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    _ = _ := by
      unfold H
      rw [Real.mul_rpow (by positivity) (by positivity), ←Real.rpow_natCast_mul (by positivity),
        show (e:ℝ)*η = ε by unfold η; field_simp, mul_assoc]

end
end ZilberPink.Coordinates.Variation
