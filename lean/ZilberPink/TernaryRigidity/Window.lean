import ZilberPink.PermutedBlocksIdentify
import ZilberPink.PermutedIdealLive
import ZilberPink.PermutedSpinGraph
import ZilberPink.TernaryRigidity.Branches
import ZilberPink.TernaryRigidity.Deformation
import ZilberPink.TernaryRigidity.Monodromy
import ZilberPink.TernaryRigidity.Returns

/-!
# Realizing the comparison on a joint regular locus

The local summand depends on the connector. It is transported to the
same prescribed based summand.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Matrix Coordinates Filter Set Function PathCover RiemannCover Infinitesimal AffineLine PlaneVariation
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {x b : punctured P} {A : ℂ → Mat r}
  {V : Variation (model P) r} {ι : Type} [Fintype ι]

namespace Blocks
variable (K : Blocks V ι) (C : Realization V A)

def regular : Set (punctured P) := {x | ∃ i, ∀ᶠ t in 𝓝 x.val,
  (FramedAt V i A (C.C i) t ∧ Agrees C i t) ∧ ∀ j, ∃ v, (K.part j).Live V i v t}

theorem open_regular : IsOpen (K.regular C) := by
  refine isOpen_iff_mem_nhds.mpr fun x ⟨i, hi⟩ => ?_
  exact (continuous_subtype_val.continuousAt.eventually hi.eventually_nhds).mono fun t h => ⟨i, h⟩

theorem dense_regular {z : Space P} {D : V.MonodromySplit (smooth P) z}
    (K : Blocks D.moving.variation ι) {F : ℂ → Mat D.s} (C : Realization D.moving.variation F)
    (hd : FlatForm.Adapted C (fun _ => 1)) (hk : ∀ j, ∃ J, IsAtom J ∧ Supported D J (K.part j))
    (x : punctured P) : ∀ᶠ y in 𝓝[≠] x, y ∈ K.regular C := by
  let i := mark x
  have ht : ∀ᶠ t in 𝓝[≠] x.val, ∀ j, ∃ v, (K.part j).Live D.moving.variation i v t := by
    refine eventually_all.mpr fun j => ?_
    obtain ⟨J, hJ, hB⟩ := hk j
    exact live_near D J (K.part j) hJ hB.image hB.kills i (hB.form i)
  have hf := (framedAt_near hd i).eventually_nhds
  have hh := eventually_nhdsWithin_iff.mp (ht.and (hf.filter_mono nhdsWithin_le_nhds))
  filter_upwards [(continuous_subtype_val.continuousAt.eventually hh).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with y hy hy'
  obtain ⟨hv, ha⟩ := hy (fun he => hy' (Subtype.ext he))
  refine ⟨i, ha.and (eventually_all.mpr fun j => ?_)⟩
  obtain ⟨v, hh⟩ := hv j
  exact hh.near.mono fun t h => ⟨v, h⟩

end Blocks

structure BlockWindow (C : Realization V A) (B : Block r) (b : punctured P) where
  i : Space P
  D : Set ℂ
  ho : IsOpen D
  hc : Convex ℝ D
  L : Block r
  label : Fin 3 → ℤ
  frame : ℂ → Mat 3
  high : ℂ → Vec 3
  good : ∀ t ∈ D, L.Good V i label frame high t
  framed : ∀ t ∈ D, FramedAt V i A (C.C i) t ∧ Agrees C i t
  p : ∀ y : punctured P, Path y b
  coherent : CoherentOn p D
  E : RationalChange 3
  iso : ∀ u v, pairing B.Q (E.l.mulVec u) (E.l.mulVec v) = pairing L.Q u v
  fits : ∀ y (hy : y.val ∈ D), L.Identifies B (binding V (p y) (agrees_patch (framed _ hy).2)) E

theorem Blocks.exists_window (K : Blocks V ι) (C : Realization V A) (k : ι)
    (hx : x ∈ K.regular C) (p : Path x b) :
    ∃ W : BlockWindow C (K.part k) b, x.val ∈ W.D ∧ Path.Homotopic.Quotient.mk (W.p x) = Path.Homotopic.Quotient.mk p := by
  obtain ⟨i, hi⟩ := hx
  obtain ⟨j, E, hE⟩ := K.binding_part p (agrees_patch hi.self_of_nhds.1.2) k
  obtain ⟨v, a, H, hm, hv⟩ := hi.self_of_nhds.2 j
  have hg := Block.good_near hm hv (hi.mono fun _ h => ⟨h.1.1.site.1, h.1.1.site.2.1⟩)
  obtain ⟨r, hr, hD⟩ := Metric.mem_nhds_iff.mp (hg.and (hi.mono fun _ h => h.1))
  let D := Metric.ball x.val r
  have hb : x.val ∈ D := Metric.mem_ball_self hr
  have hu : D ⊆ punctured P := fun _ h => (hD h).1.1
  have hc : Convex ℝ D := convex_ball _ _
  obtain ⟨t, ht, he⟩ := exists_coherentOn hc hu hb p
  refine ⟨⟨i, D, Metric.isOpen_ball, hc, K.part j, a, H, v, fun _ h => (hD h).1, fun _ h => (hD h).2,
    t, ht, E, hE.2.2, ?_⟩, hb, he⟩
  intro y hy
  obtain ⟨s, hs⟩ := inside_path hc hu hy hb
  rw [binding_eq V (t y) (t x) s _ (agrees_patch (hD hb).2.2)
    (fun u => agrees_patch (hD (hs u)).2.2) (ht _ _ _ hs), binding, transB_hom V he]
  exact hE

namespace BlockWindow
variable {B : Block r} {C : Realization V A} (W : BlockWindow C B b)

def v (t : ℂ) := W.E.l.mulVec (W.high t)
def H (t : ℂ) := W.E.l * W.frame t

theorem moving {t : ℂ} (ht : t ∈ W.D) : MovingRay W.label B.Q (W.H t) W.v t := by
  let E := W.E
  let u := W.high
  let e := E.l.mulVecLin.toContinuousLinearMap
  have h := (W.good t ht).2.2.2
  have hE (z : Vec 3) : E.v.mulVec (E.l.mulVec z) = z := by rw [mulVec_mulVec, E.vl, one_mulVec]
  have hh := E.polarized_pushPairing h.polarized
  rw [E.pushPairing_eq W.iso] at hh
  refine ⟨hh, h.shape,(e.analyticAt _).comp h.analytic, ?_, ?_, ?_, ?_⟩
  · intro hv
    apply h.nonzero
    change E.l.mulVec (u t) = 0 at hv
    simpa only [hE, mulVec_zero] using congrArg E.v.mulVec hv
  · have ht' : E.l.mulVec '' piece W.label (W.frame t) 1 = piece W.label (W.H t) 1 :=
      (columnSpace_mul ..).symm
    exact ht' ▸ mem_image_of_mem _ h.highest
  · have hd : deriv W.v t = E.l.mulVec (deriv u t) :=
      (e.hasFDerivAt.comp_hasDerivAt t h.analytic.differentiableAt.hasDerivAt).deriv
    intro c hc
    rw [hd] at hc
    apply h.moving c
    change E.l.mulVec (deriv u t) = c • E.l.mulVec (u t) at hc
    simpa only [mulVec_smul, hE] using congrArg E.v.mulVec hc
  exact h.null.mono fun _ hu => (W.iso _ _).trans hu

def localIsom (S : RationalChange 3) := W.E⁻¹*S*W.E

theorem to_local {S : RationalChange 3} (h : Isom B.Q S) : Isom W.L.Q (W.localIsom S) := by
  intro x y
  rw [←W.iso,←W.iso x y, mulVec_mulVec, mulVec_mulVec,
    ←RationalChange.mul_l, show W.E * W.localIsom S = S*W.E by simp [localIsom, mul_assoc],
    RationalChange.mul_l,←mulVec_mulVec,←mulVec_mulVec, h]

theorem local_match {S : RationalChange 3} {t u : ℂ} (h : rayMatch W.v S.l t u) :
    rayMatch W.high (W.localIsom S).l t u := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, ?_⟩
  have he := congrArg W.E.v.mulVec hk
  simpa only [localIsom, v, mulVec_smul, mulVec_mulVec, RationalChange.mul_l, RationalChange.inv_l, W.E.vl, one_mulVec,
    mul_assoc] using he

end BlockWindow
end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-!
## The transported filtration, projected to one based summand, determines the ray
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted
open Matrix Coordinates Filter Set Function PathCover RiemannCover Infinitesimal AffineLine PlaneVariation
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {x b : punctured P}

namespace Block
variable (B : Block r) (V : Variation (model P) r) (p : Path x b)

def projectedStep : Set (Vec 3) :=
  (B.proj.q * (transB V p).l).mulVec '' step V.label (V.H (mark x) (mark x)) 1

open Classical in
def carried : Vec 3 := if h : ∃ v ∈ B.projectedStep V p, v ≠ 0 then h.choose else 0

theorem carried_hom {p q : Path x b} (h : Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk q) :
    B.carried V p = B.carried V q := by
  unfold carried projectedStep
  rw [transB_hom V h]

theorem carried_mem (h : ∃ v ∈ B.projectedStep V p, v ≠ 0) :
    B.carried V p ∈ B.projectedStep V p ∧ B.carried V p ≠ 0 := by
  rw [carried, dif_pos h]
  exact h.choose_spec

end Block

variable {B : Block r} {V : Variation (model P) r} {A : ℂ → Mat r} {C : Realization V A}
namespace BlockWindow
variable (W : BlockWindow C B b) (hx : x.val ∈ W.D)
include hx

theorem projects :
    W.v x.val ∈ B.projectedStep V (W.p x) ∧
    ∀ u ∈ B.projectedStep V (W.p x), ∃ c : ℂ, u = c • W.v x.val := by
  have h := W.good _ hx
  obtain ⟨hB, hq, hs⟩ := h.2.2.1
  have hr := h.2.2.2
  have ha := agrees_patch (W.framed _ hx).2
  have he := (W.fits x hx).2.1
  rw [line_val] at hq hs
  have ht (u : Vec r) :
      (B.proj.q * (transB V (W.p x)).l).mulVec ((V.transition (V.covers _) ha).l.mulVec u) =
        W.E.l.mulVec (W.L.proj.q.mulVec u) := by
    rw [mulVec_mulVec, Matrix.mul_assoc,←RationalChange.mul_l,←binding, he, mulVec_mulVec]
  unfold Block.projectedStep
  rw [←V.transition_step (V.covers _) ha 1]
  constructor
  · have hv := hs.maps_step hB.basis (V.polarized _ _ ha).basis 1 (piece_le_step le_rfl hr.highest)
    refine ⟨_,⟨_, hv, rfl⟩, ?_⟩
    rw [ht, mulVec_mulVec _ W.L.proj.q, W.L.proj.right_inv, one_mulVec]
    rfl
  rintro _ ⟨_,⟨u, hu, rfl⟩, rfl⟩
  obtain ⟨c, hc⟩ := highest_multiple hB hr.shape hr.nonzero hr.highest
    (hq.maps_step (V.polarized _ _ ha).basis hB.basis 1 hu)
  exact ⟨c, by rw [ht, hc, mulVec_smul]; rfl⟩

theorem ray_eq : ∃ c : ℂ, c ≠ 0 ∧ B.carried V (W.p x) = c • W.v x.val := by
  obtain ⟨hm, he⟩ := W.projects hx
  obtain ⟨hv, hn⟩ := B.carried_mem V _ ⟨_, hm,(W.moving hx).nonzero⟩
  obtain ⟨c, hc⟩ := he _ hv
  exact ⟨c, fun h => hn (by rw [hc, h, zero_smul]), hc⟩

end BlockWindow

namespace Blocks
variable {ι : Type} [Fintype ι] (K : Blocks V ι) (C : Realization V A) (k : ι) (hx : x ∈ K.regular C)
local notation "T" => K.part k
include hx

private theorem spans (p : Path x b) :
    (T).carried V p ∈ (T).projectedStep V p ∧ (T).carried V p ≠ 0 ∧
      ∀ u ∈ (T).projectedStep V p, ∃ c : ℂ, u = c • (T).carried V p := by
  obtain ⟨W, h, he⟩ := K.exists_window C k hx p
  rw [←(T).carried_hom V he, show (T).projectedStep V p = (T).projectedStep V (W.p x) by
    unfold Block.projectedStep; rw [transB_hom V he]]
  obtain ⟨hm, hi⟩ := W.projects h
  obtain ⟨a, ha, hh⟩ := W.ray_eq h
  obtain ⟨hv, hn⟩ := (T).carried_mem V _ ⟨_, hm,(W.moving h).nonzero⟩
  refine ⟨hv, hn, fun u hu => ?_⟩
  obtain ⟨c, hc⟩ := hi u hu
  exact ⟨c/a, by rw [hh, smul_smul, div_mul_cancel₀ _ ha, hc]⟩

theorem carried_trans (p : Path x b) (g : Path b b) (hg : (T).proj.Respects (transB V g).l) :
    ∃ c : ℂ, c ≠ 0 ∧ (T).carried V (p.trans g) =
      c • ((T).proj.l (transB V g).l).mulVec ((T).carried V p) := by
  obtain ⟨⟨u, hu, he⟩, hn, _⟩ := K.spans C k hx (p.trans g)
  obtain ⟨c, hc⟩ := (K.spans C k hx p).2.2 _ ⟨u, hu, rfl⟩
  change (T).proj.q * (transB V g).l = (T).proj.l (transB V g).l * (T).proj.q at hg
  rw [transB_comp, RationalChange.mul_l,←Matrix.mul_assoc, hg, Matrix.mul_assoc,←mulVec_mulVec, hc, mulVec_smul] at he
  exact ⟨c, fun h => hn (by rw [←he, h, zero_smul]), he.symm⟩

end Blocks
end
end ZilberPink.Fuchsian.SpinSquare.Permuted

/-!
## Paired loops are powered before projection, so the two returns preserve the based block
-/

namespace ZilberPink.RiemannCover

theorem Paired.pow {P : Finset ℂ} {x y : PathCover.punctured P}
    {q : MvPolynomial (Fin 2) ℂ} {g : Loops x} {w : Loops y}
    (h : Paired q g w) (m : ℕ) : Paired q (g^m) (w^m) := by
  obtain ⟨γ, δ, rfl, rfl, h⟩ := h
  induction m with
  | zero =>
    have he := h 0
    rw [Path.source, Path.source] at he
    exact ⟨.refl _,.refl _, rfl, rfl, fun _ => he⟩
  | succ m ih =>
    obtain ⟨s, t, hs, ht, hk⟩ := ih
    rw [pow_succ, pow_succ,←hs,←ht]
    exact ⟨γ.trans s, δ.trans t, rfl, rfl,(show PairedPath q γ δ from h).trans hk⟩

end ZilberPink.RiemannCover

namespace ZilberPink.Fuchsian.SpinSquare.Permuted.BlockWindow
open Matrix Coordinates Filter Set Function PathCover RiemannCover Infinitesimal AffineLine PlaneVariation HalfTurns Trace
open MvPolynomial
open private analytic_eval_pair from ZilberPink.TernaryRigidity.Branches
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {b : punctured P} {V : Variation (model P) r}
  {D : V.MonodromySplit (smooth P) (mark b)}
  {J : LieIdeal ℂ (D.movingLie ℂ)} {B : Block D.s}
  {A : ℂ → Mat D.s} {C : Realization D.moving.variation A} (W : BlockWindow C B b)
  {U : Set ℂ} {f : ℂ → ℂ} {S : RationalChange 3}

theorem polynomial (hS : Isom B.Q S) (ho : IsOpen U) (hc : IsPreconnected U) (hn : U.Nonempty)
    (hD : U ⊆ W.D) (hF : MapsTo f U W.D) (hf : AnalyticOnNhd ℂ f U)
    (hm : ∀ t ∈ U, rayMatch W.v S.l t (f t)) :
    ∃ q : PlaneBranch.Poly, (∀ t ∈ U, eval ![t, f t] q = 0) ∧
      ∀ t ∈ U, ∀ᶠ u in 𝓝[≠] t, eval ![u, f u] (pderiv 1 q) ≠ 0 := by
  obtain ⟨x, hx⟩ := hn
  obtain ⟨q, hq, hr⟩ := equation_of_match (W := D.moving.variation) rfl (W.to_local hS) (hf x hx)
    ((ho.eventually_mem hx).mono fun t ht => ⟨W.good t (hD ht), W.good _ (hF ht), W.local_match (hm t ht)⟩)
  have ha (u) : AnalyticOnNhd ℂ (fun t => eval ![t, f t] u) U :=
    fun t ht => analytic_eval_pair _ analyticAt_id (hf t ht)
  refine ⟨q, fun _ ht => (ha q).eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hx hq ht, fun t ht => ?_⟩
  refine ((ha (pderiv 1 q)) t ht).eventually_eq_zero_or_eventually_ne_zero.resolve_left fun he => ?_
  obtain ⟨u, hu, hu'⟩ := (hr.and_eventually (ho.eventually_mem hx)).exists
  exact hu ((ha _).eqOn_zero_of_preconnected_of_eventuallyEq_zero hc ht he hu')

variable (hB : Supported D J B) (hJ : IsAtom J) (M : ℕ) (hM : ∀ g, levelFour D.moving.variation b (g^M) = 1)

theorem paired_map {x y : punctured P} (hx : x.val ∈ W.D) (hy : y.val ∈ W.D)
    {q : PlaneBranch.Poly} (hf : PlaneBranch.Branch q x.val y.val f) (hS : Isom B.Q S)
    (hm : ∀ᶠ t in 𝓝 x.val, rayMatch W.v S.l t (f t))
    (ι : ℚ_[2] →+* ℂ) (u : SO B.form) (hu : u.val.val.map ι = S.l) :
    LocalAction.IsPairedMap (LocalAction.powered (levelFour D.moving.variation b) (hB.representation hJ) M hM)
      (W.p x) (W.p y) q u := by
  intro g w hh
  have ha (z) (hz : z ∈ W.D) :=
    (W.ho.eventually_mem hz).mono fun t ht => And.intro (W.good t ht) (W.framed t ht).1
  have hk : levelFour D.moving.variation b (eta _ (changeLoops (W.p x) (g^M))) = 1 := by rw [map_pow, map_pow]; exact hM _
  obtain ⟨hr, _, ho⟩ := hB.preserves_levelFour _ hk
  obtain ⟨c, hc⟩ := Block.paired_binding (ha _ hx) (ha _ hy) (W.framed _ hx).2 (W.framed _ hy).2
    _ _ (W.fits x hx) (W.fits y hy) hf (W.to_local hS) (hm.mono fun _ h => W.local_match h) (hh.pow M) hr
  have hQ : (B.Q.map (algebraMap ℚ ℂ)).det ≠ 0 := by
    rw [show (B.Q.map (algebraMap ℚ ℂ)).det = _ from ((algebraMap ℚ ℂ).map_det B.Q).symm]
    exact (map_ne_zero _).mpr (hB.nondegenerate hJ)
  have hn := det_sq hQ ho
  have he : W.E.act (W.localIsom S).l = S.l := by
    change (W.E * W.localIsom S * W.E⁻¹).l = _
    simp [localIsom, mul_assoc]
  rw [he, map_pow (changeLoops (W.p x)), map_pow (changeLoops (W.p y))] at hc
  rw [map_pow] at hn
  rw [LocalAction.along_eq, LocalAction.along_eq]
  symm
  refine SO.intertwine_projective ι (hB.form_det hJ) ?_
    (hB.powered_eta hJ ι M hM _) (hB.powered_eta hJ ι M hM _) hu hc
  intro hz
  rw [hz] at hn
  norm_num at hn

theorem paired (hS : Isom B.Q S) (ho : IsOpen U) (hc : IsPreconnected U) (hn : U.Nonempty)
    (hD : U ⊆ W.D) (hF : MapsTo f U W.D) (hf : AnalyticOnNhd ℂ f U)
    (hm : ∀ t ∈ U, rayMatch W.v S.l t (f t))
    (ι : ℚ_[2] →+* ℂ) (u : SO B.form) (hu : u.val.val.map ι = S.l) :
    LocalAction.IntertwinesOn (LocalAction.powered (levelFour D.moving.variation b) (hB.representation hJ) M hM)
      W.p U f u := by
  obtain ⟨q, hq, hs⟩ := W.polynomial hS ho hc hn hD hF hf hm
  refine ⟨hf, q, fun t ht => ⟨(W.good _ (hD ht)).1,(W.good _ (hF ht)).1, hq _ ht⟩, hs, ?_⟩
  intro x y hx hy _
  exact W.paired_map hB hJ M hM (hD hx) (hy.symm ▸ hF hx)
    ⟨hf _ hx, hy.symm,(ho.eventually_mem hx).mono fun t ht => hq t ht⟩ hS
    ((ho.eventually_mem hx).mono fun t ht => hm t ht) ι u hu

end
end ZilberPink.Fuchsian.SpinSquare.Permuted.BlockWindow

/-!
## Gluing data on the joint regular locus for a single based summand
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted.Blocks
open Matrix Coordinates Filter Set PathCover RiemannCover Infinitesimal AffineLine PlaneVariation
open scoped Topology
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {b : punctured P} {V : Variation (model P) r}
  {D : V.MonodromySplit (smooth P) (mark b)} {J : LieIdeal ℂ (D.movingLie ℂ)}
  {ι : Type} [Fintype ι] (K : Blocks D.moving.variation ι) {A : ℂ → Mat D.s}
  (C : Realization D.moving.variation A) (k : ι) (hB : Supported D J (K.part k)) (hJ : IsAtom J)
  (M : ℕ) (hm : 0 < M) (hM : ∀ a, levelFour D.moving.variation b (a^M) = 1)

def rayModel : RayModel b where
  Q := (K.part k).Q
  symm := by
    obtain ⟨a, H, h⟩ := exists_local_frame D J _ hJ hB.image hB.kills (mark b) (hB.form _)
    exact FrickeSpin.rank_three_symmetric h.self_of_nhds.2.1
  det := hB.nondegenerate hJ
  sys := LocalAction.powered _ (hB.representation hJ) M hM
  cont := LocalAction.powered_continuous _ _ _ _ (hB.continuous_representation hJ)
  rigid := hB.rigid_powered hJ hm hM
  compact := LocalAction.powered_twists _ _ _ _ (continuous_levelFour _ _) (hB.continuous_representation hJ)
  regular := K.regular C
  carried := (K.part k).carried D.moving.variation
  hom := (K.part k).carried_hom D.moving.variation

theorem covered : (K.rayModel C k hB hJ M hm hM).Covered := by
  intro x hx p
  obtain ⟨W, hw, he⟩ := K.exists_window C k hx p
  let U := W.D ∩ Subtype.val '' K.regular C
  have ho : IsOpen U := W.ho.inter ((isOpen_punctured P).isOpenMap_subtype_val _ (K.open_regular C))
  refine ⟨⟨U, ho, fun t ht => (W.good t ht.1).1, ?_, W.p, ?_, W.label, W.H, W.v,
    fun ht => W.moving ht.1, fun ht => W.ray_eq ht.1, ?_⟩,⟨hw, mem_image_of_mem _ hx⟩, he⟩
  · rintro y ⟨_, z, hz, eq⟩
    exact Subtype.ext eq ▸ hz
  · exact fun _ _ _ h => W.coherent _ _ _ fun t => (h t).1
  intro S T f hS hT hc hn hi hF hf hR i u hu
  exact W.paired hB hJ M hM hS hT hc hn (fun _ h => (hi h).1) (fun _ h => (hF h).1) hf hR i u hu

end
end ZilberPink.Fuchsian.SpinSquare.Permuted.Blocks
