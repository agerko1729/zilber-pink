import ZilberPink.BoundaryMatch.DoublePole
import ZilberPink.ModularCusp.PairBounds

/-!
# Finiteness for two disjoint correspondences on a curve with four poles
-/

/-!
## A parameter detecting first-order contact at a simultaneous pole

The first reciprocal invariant and the three errors suffice to
recover all six limits, including the unit ratio at finite places.
-/

namespace ZilberPink.Legendre.CM.PoleLimits
open Coordinates Filter Node.HeckeTarget
open scoped Topology
open private exists_detector from ZilberPink.PoleCurve.Parameter
noncomputable section

private theorem ratio_shift {I : Type} {x y : I → ℂ} {l : Filter I} {a : ℂ}
    (hn : ∀ᶠ p in l,x p ≠ 0) (hx : Tendsto (fun p => (x p)⁻¹) l (𝓝 0))
    (he : Tendsto (fun p => x p * (y p-x p-a)) l (𝓝 0)) :
    Tendsto (fun p => y p/x p) l (𝓝 1) := by
  have h := ((hx.const_mul a).const_add 1).add (he.mul (hx.pow 2))
  simp only [mul_zero,add_zero,zero_mul] at h
  refine h.congr' ?_
  filter_upwards [hn] with p hp
  field_simp
  ring

theorem diverges_shift {I : Type} {x y : I → ℂ} {l : Filter I} {a : ℂ}
    (hx : Tendsto (fun p => ‖x p‖) l atTop)
    (he : Tendsto (fun p => x p * (y p-x p-a)) l (𝓝 0)) :
    Tendsto (fun p => ‖y p‖) l atTop := by
  have hn := (hx.eventually (eventually_gt_atTop 0)).mono fun p h => norm_pos_iff.mp h
  have hi : Tendsto (fun p => (x p)⁻¹) l (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [norm_inv,Function.comp_def] using tendsto_inv_atTop_zero.comp hx
  have hr := (ratio_shift hn hi he).norm
  rw [norm_one] at hr
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [hx.eventually (eventually_ge_atTop (2*b)),hn,
    hr.eventually (lt_mem_nhds (by norm_num : (1:ℝ)/2 < 1))] with p hp hn' hb
  rw [norm_div,lt_div_iff₀ (norm_pos_iff.mpr hn')] at hb
  linarith only [hp,hb]

theorem parameter_shift {B : ModelObj} {hb : B.M.StableOverAlgebraics}
    (hd : sdim (whole B.X) ≤ 1) {x y u v : B.X → ℂ} {a : ℂ}
    (fx : Scalar hb x) (fy : Scalar hb y) (fa : Scalar hb (fun p => x p*(y p-x p-a)))
    (fu : Scalar hb u) (fv : Scalar hb v) (nx : ∀ p,x p ≠ 0) (ny : ∀ p,y p ≠ 0)
    {l : Filter B.X} [l.NeBot] (hx : Tendsto (fun p => (x p)⁻¹) l (𝓝 0))
    (ha : Tendsto (fun p => x p*(y p-x p-a)) l (𝓝 0))
    (hu : Tendsto u l (𝓝 0)) (hv : Tendsto v l (𝓝 0)) :
    ∃ (t : B.X → ℂ) (X Y R A U V : Fiber), (∀ w, {p | t p = w}.Finite) ∧
      (∀ i,X.a i = 0) ∧ (∀ i,Y.a i = 0) ∧ (∀ i,R.a i = 1) ∧
      (∀ i,A.a i = 0) ∧ (∀ i,U.a i = 0) ∧ (∀ i,V.a i = 0) ∧
      ∀ p, X.On (t p) (x p)⁻¹ ∧ Y.On (t p) (y p)⁻¹ ∧ R.On (t p) (y p/x p) ∧
        A.On (t p) (x p*(y p-x p-a)) ∧ U.On (t p) (u p) ∧ V.On (t p) (v p) := by
  have fs := fx.inv nx
  have hne := fun p => inv_ne_zero (nx p)
  obtain ⟨q,fq,hq⟩ := compress hd fs fu fv hne 0 0
  obtain ⟨r,fr,hr⟩ := compress hd fs fa fq hne 0 0
  have hr₀ := (hr l hx).mpr ⟨ha,(hq l hx).mpr ⟨hu,hv⟩⟩
  obtain ⟨t,ht,hdet⟩ := exists_detector hd fs fr hne hx hr₀
  have ratio (m : Filter B.X) [m.NeBot] (h : Tendsto (fun p => (x p)⁻¹) m (𝓝 0))
      (e : Tendsto r m (𝓝 0)) : Tendsto (fun p => y p/x p) m (𝓝 1) :=
    ratio_shift (.of_forall nx) h ((hr m h).mp e).1
  have fR : Scalar hb (fun p => y p/x p) := by simpa only [div_eq_mul_inv] using fy.mul fs
  obtain ⟨X,hX,gX⟩ := hdet _ fs 0 (fun _ _ h _ => h)
  obtain ⟨Y,hY,gY⟩ := hdet _ (fy.inv ny) 0 (by
    intro m _ h e
    have hi := h.div (ratio m h e) one_ne_zero
    rw [zero_div] at hi
    exact hi.congr' (.of_forall fun p => by dsimp; field_simp [nx p,ny p]))
  obtain ⟨R,hR,gR⟩ := hdet _ fR 1 ratio
  obtain ⟨A,hA,gA⟩ := hdet _ fa 0 (fun m _ h e => ((hr m h).mp e).1)
  obtain ⟨U,hU,gU⟩ := hdet _ fu 0 (fun m _ h e => ((hq m h).mp ((hr m h).mp e).2).1)
  obtain ⟨V,hV,gV⟩ := hdet _ fv 0 (fun m _ h e => ((hq m h).mp ((hr m h).mp e).2).2)
  exact ⟨t,X,Y,R,A,U,V,ht,hX,hY,hR,hA,hU,hV,fun p => ⟨gX p,gY p,gR p,gA p,gU p,gV p⟩⟩

end
end ZilberPink.Legendre.CM.PoleLimits

/-!
## Two disjoint isogenies on a curve with a translated cusp

A single end of the curve supplies a parameter with finite fibers.
For a point with both matches we use the pair whose least isogeny
degree is larger. The resulting height bound controls the parameter
for every degree of that pair.
-/

namespace ZilberPink.Legendre.ModularValuation
open Set Filter Coordinates Factors DisjointCusp TriangleCusp ModelObj IncidenceCount
open ConjugateCount Precision.LineApprox CM.PoleLimits
open scoped Topology
open private extend_parameter pairs_below from ZilberPink.BoundaryMatch.Finiteness
open private open_at_both from ZilberPink.BoundaryMatch.SharedPole
noncomputable section

def ShiftCusp (Y : Subvariety (power 4).X) (a e d : ℚ) : Prop :=
  ∃ f : Filter (power 4).X, f.NeBot ∧ (∀ᶠ p in f,p ∈ (Y : Set (power 4).X)) ∧
    Tendsto (fun p => ‖invariant p 0‖) f atTop ∧
    Tendsto (fun p => invariant p 0*(invariant p 1-invariant p 0-a)) f (𝓝 0) ∧
    Tendsto (fun p => invariant p 0*(invariant p 2-invariant p 0-e)) f (𝓝 0) ∧
    Tendsto (fun p => invariant p 0*(invariant p 3-invariant p 0-((e:ℂ)+d))) f (𝓝 0)

variable {Y : Subvariety (power 4).X}

private theorem finite_of_pair_indices (hd : sdim Y ≤ 1) (hi : ¬ConstantSlot Y 0)
    {S : Set (power 4).X} (hS : S ⊆ DisjointCusp.below (TriangleCusp.joint 4).V Y)
    (hm : S ⊆ coincidences Y) (t : (power 4).X → ℂ) (hf : ∀ w, {x ∈ S | t x = w}.Finite)
    {P : PrimeChart.Pol 2} (hp : P ≠ 0) (hr : ∀ x ∈ S, MvPolynomial.eval ![invariant x 0,t x] P = 0)
    (ha : ∀ x ∈ S, ∀ i, IsAlgebraic ℚ (invariant x i))
    {H : ℝ} {b : ℕ} (hH : 0 ≤ H)
    (ht : ∀ x ∈ S, ∀ {M N : ℕ}, 0 < M → 0 < N →
      CM.Correspondence M (invariant x 0) (invariant x 1) →
      CM.Correspondence N (invariant x 2) (invariant x 3) →
      IsAlgebraic ℚ (t x) ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (w : K), (w:ℂ) = t x →
        absoluteHeight w ≤ H*(1 + Real.log (↑(max M N):ℝ))^b) :
    S.Finite := by
  classical
  let m (x : (power 4).X) (u v : Fin 4) (M : ℕ) :=
    0 < M ∧ CM.Correspondence M (invariant x u) (invariant x v)
  let R := {x ∈ S | ∀ M, m x 0 1 M → ∃ N, m x 2 3 N ∧ N ≤ M}
  have half {T : Set (power 4).X} (hT : T ⊆ S) {u v : Fin 4}
      (hv : ∀ x ∈ S, relatedJ (invariant x u) (invariant x v))
      (pair : ∀ x ∈ T, ∀ L, m x u v L → ∃ M N, m x 0 1 M ∧ m x 2 3 N ∧ max M N = L) :
      T.Finite := by
    refine finite_of_auxiliary_height hd hi (hT.trans hS) t
      (fun w => (hf w).subset (fun _ hx => ⟨hT hx.1,hx.2⟩)) hp
      (fun x hx => hr x (hT hx)) (fun x hx => hv x (hT hx)) ?_ hH b ?_
    · intro x hx
      obtain ⟨L,hL⟩ := hv x (hT hx)
      obtain ⟨M,N,hM,hN,_⟩ := pair x hx L hL
      exact ⟨ha x (hT hx) 0,ha x (hT hx) u,(ht x (hT hx) hM.1 hN.1 hM.2 hN.2).1⟩
    intro x hx L hL he K _ w hw
    obtain ⟨M,N,hM,hN,rfl⟩ := pair x hx L ⟨hL,he⟩
    exact (ht x (hT hx) hM.1 hN.1 hM.2 hN.2).2 K w hw
  have hR : R.Finite := by
    apply half (fun _ hx => hx.1) (fun x hx => (matched_iff x 0 1).mp (hm hx).2.1)
    intro x hx M hM
    obtain ⟨N,hN,hle⟩ := hx.2 M hM
    exact ⟨M,N,hM,hN,max_eq_left hle⟩
  have hR' : (S \ R).Finite := by
    apply half (fun _ hx => hx.1) (fun x hx => (matched_iff x 2 3).mp (hm hx).2.2)
    intro x hx N hN
    have h : ¬∀ M, m x 0 1 M → ∃ L, m x 2 3 L ∧ L ≤ M := fun h => hx.2 ⟨hx.1,h⟩
    push Not at h
    obtain ⟨M,hM,hh⟩ := h
    exact ⟨M,N,hM,hN,max_eq_right (hh N hN).le⟩
  exact (hR.union hR').subset (fun x hx => (em (x ∈ R)).imp_right (fun h => ⟨hx,h⟩))

theorem ShiftCusp.finite_pairs {a e d : ℚ} (h : ShiftCusp Y a e d) (hd : sdim Y ≤ 1)
    (hr : (TriangleCusp.joint 4).V.data.a Y = 4) (hb : CM.TripleCusp.ShiftBound a e d) :
    (coincidences Y).Finite := by
  by_cases ha : Chow.DefinedOverAlgebraics (power 4).M.chow (Y : Set (power 4).X)
  swap
  · exact finite_pairs_nonarithmetic hd hr ha
  obtain ⟨f,hf,hY,hx,h₁,h₂,h₃⟩ := h
  letI := hf
  have hi : ¬ConstantSlot Y 0 := by
    rintro ⟨v,hv⟩
    obtain ⟨p,hp,he⟩ := (hY.and (hx.eventually (eventually_gt_atTop ‖v‖))).exists
    exact (ne_of_gt he) (congrArg norm (hv p hp))
  obtain ⟨T,hT,nx,ny⟩ := open_at_both hd ha hY hx (diverges_shift hx h₁)
  letI := hT
  let L := comap T.val f
  have hg : Tendsto T.val L f := tendsto_comap
  let u (i : Fin 4) (p : T.obj.X) := invariant (T.val p) i
  have hu (i : Fin 4) : Scalar T.stable (u i) := by
    have he : Scalar (DisjointCusp.stable 4) (fun p => invariant p i) :=
      ⟨regular_jMap.comp (origin.slot_regular line 4 i),fun σ p => invariant_act σ p i⟩
    exact he.restrict T
  have hy (i : Fin 4) (c : ℚ) : Scalar T.stable (fun p => u 0 p*(u i p-u 0 p-c)) := by
    have hc : IsAlgebraic ℚ (c:ℂ) := by simpa using isAlgebraic_algebraMap (A:=ℂ) c
    exact (hu 0).mul (((hu i).sub (hu 0)).sub ((hu 0).constant ⟨_,mem_algebraicClosure_iff.mpr hc⟩))
  have hz := hy 3 (e+d)
  rw [Rat.cast_add] at hz
  have hinv : Tendsto (fun p => (u 0 p)⁻¹) L (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simpa only [u,norm_inv,Function.comp_def] using tendsto_inv_atTop_zero.comp (hx.comp hg)
  obtain ⟨s,X,W,R,A,B,C,hs,hX,hW,hR,hA,hB,hC,he⟩ :=
    parameter_shift (T.dimension.le.trans hd) (hu 0) (hu 1) (hy 1 a) (hy 2 e) hz nx ny
      hinv (h₁.comp hg) (h₂.comp hg) (h₃.comp hg)
  obtain ⟨t,ht,he'⟩ := extend_parameter T hd s hs
  obtain ⟨P,hP,hrel⟩ := X.auxiliary_relation hX
  obtain ⟨H,b,hH,hbound⟩ := hb.height hX hW hR hA hB hC
  let E := {p ∈ (Y : Set (power 4).X) | t p = 0 ∨ CM.Correspondence 1 (invariant p 0) (invariant p 1)}
  have hE : E.Finite := by
    apply ((ht 0).union (bounded_matches hd (by decide : (0:Fin 4) ≠ 1) hr 1)).subset
    rintro p ⟨hp,h | h⟩
    · exact .inl ⟨hp,h⟩
    exact .inr ⟨hp,1,zero_lt_one,le_rfl,h⟩
  let S := coincidences Y \ E
  have hS : S ⊆ DisjointCusp.below (TriangleCusp.joint 4).V Y := fun _ hp => pairs_below hd hr hp.1
  have hnz (p) (hp : p ∈ S) : t p ≠ 0 := fun e => hp.2 ⟨hp.1.1,.inl e⟩
  have hfin : S.Finite := by
    refine finite_of_pair_indices hd hi hS (fun _ hp => hp.1) t
      (fun w => (ht w).subset (fun _ hp => ⟨hp.1.1.1,hp.2⟩)) hP ?_
      (fun _ hp => algebraic_invariant_below hd ha (hS hp)) (b:=b) hH ?_
    · intro p hp
      obtain ⟨q,rfl,hq⟩ := (he' p hp.1.1).resolve_left (hnz p hp)
      exact hrel (nx q) (hnz _ hp) (by rw [hq]; exact (he q).1)
    intro p hp M N hM hN m n
    obtain ⟨q,rfl,hq⟩ := (he' p hp.1.1).resolve_left (hnz p hp)
    rw [hq]
    obtain ⟨xt,yt,rt,at',bt,ct⟩ := he q
    exact hbound (nx q) (ny q) hM hN m n (fun e => hp.2 ⟨hp.1.1,.inr e⟩) xt yt rt at' bt ct
  exact (hE.union hfin).subset (fun p hp => (em (p ∈ E)).imp_right (fun h => ⟨hp,h⟩))

end
end ZilberPink.Legendre.ModularValuation
