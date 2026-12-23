import ZilberPink.SliceWitnessRegion
import ZilberPink.SliceWitnessRank
import ZilberPink.LevelReturnLabels
import ZilberPink.SliceWitnessBranch
import ZilberPink.SliceWitnessOffsets
import ZilberPink.SliceWitnessPersist

/-!
# Replacing a complex parallel slice by one of subpower arithmetic cost
-/

/-!
## A varying first coordinate certifies projection rank drop
-/

namespace ZilberPink.Precision.Locus

open Set Filter Function Coordinates PrimeChart MvPolynomial Separation Module
open scoped Topology
noncomputable section

variable {n d : ℕ} (i : Fin d ↪ Fin n) {t : ℂ} {F : ℂ → Vec n}

theorem vertical_tangent {P : Spec n} {k : Fin n} (hF : AnalyticAt ℂ F t)
    (hm : ∀ᶠ v in 𝓝 t, F v ∈ PrimeChart.locus P)
    (hp : ∀ᶠ v in 𝓝 t, F v ∘ i = F t ∘ i) (hk : ∀ᶠ v in 𝓝 t, F v k = v) :
    ∃ v ∈ zariskiTangent P (F t), v ≠ 0 ∧ v ∘ i = 0 := by
  let v := fderiv ℂ F t 1
  refine ⟨v,(mem_zariskiTangent _ _ _).mpr ?_,?_,?_⟩
  · intro q hq
    let f := fun y : Vec n => eval y q
    have ha : AnalyticAt ℂ f (F t) := AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp analyticAt_id) q
    have he : f ∘ F =ᶠ[𝓝 t] fun _ => 0 := hm.mono fun _ h => h q hq
    have hd := he.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_comp _ ha.differentiableAt hF.differentiableAt,fderiv_const_apply] at hd
    exact DFunLike.congr_fun hd 1
  · let L : Vec n →L[ℂ] ℂ := ContinuousLinearMap.proj k
    have he : L ∘ F =ᶠ[𝓝 t] id := hk
    have hd := he.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_comp _ L.differentiableAt hF.differentiableAt,L.fderiv,fderiv_id] at hd
    have hv : v k = 1 := DFunLike.congr_fun hd 1
    exact fun h => one_ne_zero (hv.symm.trans (congrFun h k))
  let L := selectMap i
  have he : L ∘ F =ᶠ[𝓝 t] fun _ => F t ∘ i := hp
  have hd := he.fderiv_eq (𝕜 := ℂ)
  rw [fderiv_comp _ L.differentiableAt hF.differentiableAt,L.fderiv,fderiv_const_apply] at hd
  exact DFunLike.congr_fun hd 1

namespace MaximalSystem

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {w : ℕ → Vec n} (N : MaximalSystem I u w)

theorem vertical_of_tests {k : Fin n} {g : ℕ → ℂ → Vec n} {b : ℕ → ℂ}
    (hg : ∀ a, AnalyticAt ℂ (g a) (b a)) (he : ∀ a, g a (b a) = w a)
    (hp : ∀ a, ∀ᶠ v in 𝓝 (b a), g a v ∘ i = g a (b a) ∘ i)
    (hk : ∀ a, ∀ᶠ v in 𝓝 (b a), g a v k = v)
    (hm : ∀ a, ∀ p ∈ tests (Fin n) (u a), eval (w a) p = 0 → ∀ᶠ v in 𝓝 (b a), eval (g a v) p = 0) :
    ∀ᶠ a in (I : Filter ℕ), ∃ v ∈ zariskiTangent (N.prime a) (w a), v ≠ 0 ∧ v ∘ i = 0 := by
  have ht (j) : ∀ᶠ a in (I : Filter ℕ), N.p a j ∈ tests (Fin n) (u a) := by
    obtain ⟨r,hr,hs⟩ := (N.system.low j).exists_budget
    filter_upwards [hr 1,hs] with a ha hb
    exact tests_mono _ (by simpa only [pow_one] using ha) hb
  filter_upwards [eventually_all.mpr ht,N.system.zero] with a ha hz
  have ht : Tendsto (g a) (𝓝 (b a)) (𝓝 (w a)) := (he a) ▸ (hg a).continuousAt.tendsto
  have hy : ∀ᶠ v in 𝓝 (b a), g a v ∈ PrimeChart.locus (N.prime a) := by
    filter_upwards [ht.eventually ((N.chart a).locus_iff hz),
      (eventually_all_finset N.s).mpr (fun j hj => hm a _ (ha j) (hz j hj))] with v h hv
    exact h.mpr hv
  have hv := vertical_tangent i (hg a) hy (hp a) (hk a)
  rwa [he a] at hv

end MaximalSystem
end
end ZilberPink.Precision.Locus

/-!
## Moving inside a curve until every test through the point vanishes on its branch
-/

namespace ZilberPink.RiemannCover.Model

open Set Function Filter Metric PathCover Coordinates PrimeChart MvPolynomial
open scoped Topology
noncomputable section

variable {P : Finset ℂ} {n d : ℕ} (M : Model P n) [ConnectedSpace M.Ω]

theorem analytic_at_pos (w : M.Ω) : ∃ g : ℂ → Vec (n+1),
    AnalyticAt ℂ g (M.π w).val ∧ g (M.π w).val = M.F.pos w ∧
      ∀ᶠ v in 𝓝 (M.π w).val, g v ∈ M.F.affine ∧ g v 0 = v := by
  choose f hf he using fun i => (M.F.controlled_pos i).germ w
  let g := fun t i => f i t
  have he' : ∀ᶠ t in 𝓝 w, M.F.pos t = g (M.π t).val :=
    (eventually_all.mpr he).mono fun _ h => funext h
  refine ⟨g,analyticAt_pi_iff.mpr hf,he'.self_of_nhds.symm,?_⟩
  have ho := (isOpen_punctured P).isOpenMap_subtype_val.comp M.S.cover.isOpenMap
  refine mem_of_superset (ho.image_mem_nhds he') ?_
  rintro _ ⟨t,ht,rfl⟩
  change g (M.π t).val ∈ M.F.affine ∧ g (M.π t).val 0 = _
  change M.F.pos t = g (M.π t).val at ht
  rw [← ht]
  exact ⟨M.F.pos_mem _,rfl⟩

theorem joined_branch {U : Set (Vec (n+1))} (hu : IsOpen U) {z : Vec (n+1)}
    (hz : z ∈ M.F.affine ∩ U) (b : Vec d) (S : Finset (Pol ((n+1)+d))) :
    ∃ (t : ℂ) (g : ℂ → Vec (n+1)),
      JoinedIn (M.F.affine ∩ U) z (g t) ∧ AnalyticAt ℂ (fun v => Fin.append (g v) b) t ∧
      (∀ᶠ v in 𝓝 t, g v 0 = v) ∧
      ∀ p ∈ S, eval (Fin.append (g t) b) p = 0 → ∀ᶠ v in 𝓝 t, eval (Fin.append (g v) b) p = 0 := by
  obtain ⟨w,hw⟩ := M.F.realized ⟨z,hz.1⟩
  let x := (M.π w).val
  obtain ⟨g,hg,h₀,he⟩ := M.analytic_at_pos w
  have h₁ : g x = z := h₀.trans hw
  let F := fun t => Fin.append (g t) b
  have hF : AnalyticAt ℂ F x := by
    apply analyticAt_pi_iff.mpr
    intro i
    induction i using Fin.addCases with
    | left i => simpa only [F,Fin.append_left] using analyticAt_pi_iff.mp hg i
    | right i => simp only [Fin.append_right]; exact analyticAt_const
  have hp (p : Pol ((n+1)+d)) : ∀ᶠ t in 𝓝[≠] x, eval (F t) p = 0 → ∀ᶠ v in 𝓝 t, eval (F v) p = 0 := by
    have ha : AnalyticAt ℂ (fun t => eval (F t) p) x :=
      AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp hF) p
    rcases ha.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact (h.eventually_nhds.filter_mono nhdsWithin_le_nhds).mono fun _ h _ => h
    exact h.mono fun _ h he => (h he).elim
  have hh : ∀ᶠ t in 𝓝 x, ContinuousAt g t ∧ g t ∈ M.F.affine ∩ U := by
    filter_upwards [hg.eventually_analyticAt,he,hg.continuousAt.tendsto.eventually (hu.eventually_mem (h₁.symm ▸ hz.2))]
      with t h he ht
    exact ⟨h.continuousAt,he.1,ht⟩
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hh
  have hv := (isOpen_ball.eventually_mem (mem_ball_self (x:=x) hr)).and (hF.eventually_analyticAt.and he.eventually_nhds)
  obtain ⟨v,⟨hv,ha,he⟩,hp⟩ := ((hv.filter_mono nhdsWithin_le_nhds).and ((eventually_all_finset S).mpr (fun p _ => hp p))).exists
  refine ⟨v,g,?_,ha,he.mono fun _ h => h.2,hp⟩
  have hi := ((convex_ball _ _).isPathConnected ⟨_,mem_ball_self hr⟩).joinedIn _ (mem_ball_self hr) _ hv
  rw [← h₁]
  exact (hi.map_continuousOn (fun _ h => (hs h).1.continuousWithinAt)).mono (image_subset_iff.mpr fun _ h => (hs h).2)

end
end ZilberPink.RiemannCover.Model

/-!
## Projection onto the offsets drops dimension on the arithmetic locus
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CoverProjection

open Set Filter PrimeChart PathCover Function Topology
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {F : M.CoverProjection (d+1)} {A : ParallelSlices F.p} (D : F.ParallelField A)
open MvPolynomial PrimeChart.ArithmeticProjection Separation
open RiemannCover GaloisPacket LevelReturn Module
namespace ParallelField

open Precision Locus RealSampling Metric
variable {I : Ultrafilter ℕ} {u : ℕ → ℕ}
namespace Constrained

variable {t : ℕ → Vec ((n+1)+d)} {Q : ℕ → Finset (JetRing ((n+1)+(n+1)))} {T : ℕ → Finset (JetRing (n+1))}

variable [IrreducibleSpace X] (a : ℕ → A.offsets) {z : ℕ → Vec (n+1)}

theorem exists_system (hu : Tendsto u (I : Filter ℕ) atTop)
    {U : ℕ → Set (Vec (n+1))} (hU : ∀ k, IsOpen (U k))
    (hz : ∀ k, z k ∈ F.plate A (a k) ∩ U k) :
    ∃ (w : ℕ → Vec ((n+1)+d)) (N : MaximalSystem I u w) (H : MaximalSystem I u (fun k => w k ∘ R n d)),
      (∀ k, JoinedIn (F.plate A (a k) ∩ U k) (z k) (w k ∘ L n d)) ∧
      (∀ k, w k ∘ R n d = (a k).val) ∧ dimension H.s < dimension N.s := by
  classical
  let G := fun k => (F.curve (A.line (a k))).planeModel
  have hs (k) : z k ∈ (G k).F.affine ∩ U k := by
    rw [show (G k).F.affine = _ from F.affine_eq_plate A (a k)]
    exact hz k
  choose b g hp hg hv ht using fun k =>
    (G k).joined_branch (hU k) (hs k) (a k).val (tests_finite (Fin ((n+1)+d)) (u k)).toFinset
  let f := fun k t => Fin.append (g k t) (a k).val
  let w := fun k => f k (b k)
  obtain ⟨N⟩ := exists_maximalSystem hu w
  obtain ⟨H⟩ := exists_maximalSystem hu (fun k => w k ∘ R n d)
  have hl (k t) : f k t ∘ L n d = g k t := funext fun i => Fin.append_left ..
  have hr (k t) : f k t ∘ R n d = (a k).val := funext fun i => Fin.append_right ..
  refine ⟨w,N,H,?_,fun k => hr k _,N.projection_drop (R n d) H hu ?_⟩
  · intro k
    rw [← F.affine_eq_plate A (a k),show w k ∘ L n d = _ from hl k _]
    exact hp k
  apply N.vertical_of_tests (R n d) (g:=f) (k:=L n d 0) hg (fun _ => rfl)
  · exact fun k => .of_forall fun t => (hr k t).trans (hr k _).symm
  · exact fun k => (hv k).mono fun t h => (congrFun (hl k t) 0).trans h
  exact fun k p h => ht k p ((tests_finite (Fin ((n+1)+d)) (u k)).mem_toFinset.mpr h)

end Constrained
end ParallelField
end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection

/-!
## Sampling in both regular loci while avoiding the excluded offsets
-/

namespace ZilberPink.Coordinates.ProjectiveModel.CoverProjection

open Set Filter PrimeChart PathCover Function Topology
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {F : M.CoverProjection (d+1)} {A : ParallelSlices F.p} (D : F.ParallelField A)
open MvPolynomial PrimeChart.ArithmeticProjection Separation
open RiemannCover GaloisPacket LevelReturn Module
namespace ParallelField

open Precision Locus RealSampling Metric
variable {I : Ultrafilter ℕ} {u : ℕ → ℕ}
namespace Constrained

variable {t : ℕ → Vec ((n+1)+d)} {Q : ℕ → Finset (JetRing ((n+1)+(n+1)))} {T : ℕ → Finset (JetRing (n+1))}

variable (N : MaximalSystem I u t) (H : MaximalSystem I u (fun k => t k ∘ R n d))

def regularPiece (F : M.CoverProjection (d+1)) (q : Pol d) (k : ℕ)
    (Q : Finset (JetRing ((n+1)+(n+1)))) : Set (Vec ((n+1)+d)) :=
  {v ∈ (N.chart k).regularOpen 1 | v ∘ L n d ∈ Locus.positive Q ∧ eval (v ∘ L n d) F.pole ≠ 0 ∧
    eval (v ∘ R n d) q ≠ 0 ∧ eval (v ∘ R n d) (jac (H.p k)).det ≠ 0}

include D in
theorem reachable (hu : Tendsto u (I : Filter ℕ) atTop) {q : Pol d} (hq : Algebraic q)
    (hQ : LowHeightList I u Q)
    (hz : ∀ k, t k ∘ L n d ∈ range (F.position A) ∩ Locus.positive (Q k))
    (hr : ∀ᶠ k in (I : Filter ℕ), eval (t k ∘ R n d) q ≠ 0) :
    ∃ v : ℕ → Vec ((n+1)+d), Small I u v ∧
      ∀ᶠ k in (I : Filter ℕ), JoinedIn (regularPiece N H F q k (Q k)) (t k) (v k) := by
  classical
  let f := fun k => rename (L n d) F.pole * rename (R n d) (q * (jac (H.p k)).det)
  let S := fun k => insert (normTest (f k)) (projectTests (L n d) (Q k))
  have hp : LowHeight I u (fun _ => F.pole) := lowHeight_const hu (fun e => D.algebraic_of_mem (D.pole e))
  have hf : LowHeight I u f := (hp.rename (L n d)).mul
    (((lowHeight_const hu hq).mul ((H.low_jac hu).det hu) hu).rename (R n d)) hu
  obtain ⟨b,hb,hb'⟩ := hQ.exists_budget
  have hS : LowHeightList I u S := low_insert hu (low_normTest hu hf)
    (lowHeightList_of_tests hu hb (hb'.mono fun k h => projectTests_cost (L n d) h))
  have he (k) (v : Vec ((n+1)+d)) : v ∈ Locus.positive (S k) ↔ v ∘ L n d ∈ Locus.positive (Q k) ∧
      eval (v ∘ L n d) F.pole ≠ 0 ∧ eval (v ∘ R n d) q ≠ 0 ∧ eval (v ∘ R n d) (jac (H.p k)).det ≠ 0 := by
    rw [← positive_projectTests]
    simp only [S,Locus.positive,mem_setOf_eq,Finset.forall_mem_insert,normTest_eval,sq_pos_iff,norm_ne_zero_iff,
      f,map_mul,eval_rename,mul_ne_zero_iff]
    exact and_comm
  have ht : ∀ᶠ k in (I : Filter ℕ), t k ∈ Locus.positive (S k) := by
    filter_upwards [hr] with k hr
    refine (he ..).mpr ⟨(hz k).2,((D.equations _).mp (hz k).1).1,hr,?_⟩
    rw [RingHom.map_det]
    exact H.det k
  obtain ⟨v,hv,hpath⟩ := N.exists_reachable_sample hu hS ht
  refine ⟨v,hv,hpath.mono fun k h => h.mono fun w hw => ⟨⟨hw.2,?_⟩,(he ..).mp hw.1.1⟩⟩
  rw [mul_one,RingHom.map_det]
  exact hw.1.2.1

end Constrained
end ParallelField
end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection

/-! ## Replacing the parallel slice -/

namespace ZilberPink.Coordinates.ProjectiveModel.CoverProjection

open Set Filter PrimeChart PathCover Function Topology
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}
    {F : M.CoverProjection (d+1)} {A : ParallelSlices F.p} (D : F.ParallelField A)
open MvPolynomial PrimeChart.ArithmeticProjection Separation
open RiemannCover GaloisPacket LevelReturn Module
namespace ParallelField

open Precision Locus RealSampling Metric
variable {I : Ultrafilter ℕ} {u : ℕ → ℕ}
namespace Constrained

variable {t : ℕ → Vec ((n+1)+d)} {Q : ℕ → Finset (JetRing ((n+1)+(n+1)))} {T : ℕ → Finset (JetRing (n+1))}

def Replacement (F : M.CoverProjection (d+1)) (A : ParallelSlices F.p)
    (Q : Finset (JetRing ((n+1)+(n+1)))) (T : Finset (JetRing (n+1))) (z : Vec (n+1)) (s : ℕ) : Prop :=
  ∃ (a : A.offsets) (v : Vec (n+1)), ArithmeticCost a.val s s ∧
    JoinedIn (region F A Q T) z v ∧ v ∈ F.plate A a ∧ F.plate A a ⊆ zeros T

variable [IrreducibleSpace X] (a : ℕ → A.offsets) {z : ℕ → Vec (n+1)} {B : ℕ → Finset (JetRing (n+1))}

include D in
theorem exists_replacement (hu : Tendsto u (I : Filter ℕ) atTop)
    (hQ : LowHeightList I u Q) (hT : LowHeightList I u T)
    (hz : ∀ k, z k ∈ F.plate A (a k) ∩ Locus.positive (Q k))
    (ht : ∀ k, F.plate A (a k) ⊆ zeros (T k)) (hb : ∀ k, CutsOut F A (T k) (B k) (z k)) :
    ∃ b : ℕ → ℕ, Subpower I b u ∧ ∀ᶠ k in (I : Filter ℕ), Replacement F A (Q k) (B k) (z k) (b k) := by
  let U := fun k => Locus.positive (Q k) ∩ interior {y | y ∈ range (F.position A) → y ∈ zeros (T k) → y ∈ zeros (B k)}
  have hU k : IsOpen (U k) := (isOpen_positive _).inter isOpen_interior
  have hinit k : z k ∈ F.plate A (a k) ∩ U k := ⟨(hz k).1,(hz k).2,mem_interior_iff_mem_nhds.mpr (hb k)⟩
  have hsub k : F.plate A (a k) ∩ U k ⊆ region F A (Q k) (B k) :=
    fun _ h => ⟨⟨h.1.1,h.2.1⟩,interior_subset h.2.2 h.1.1 (ht k h.1)⟩
  obtain ⟨w,N,H,hw,ha,hd⟩ := exists_system a hu hU hinit
  obtain ⟨q,hq,hr,he⟩ := A.arithmetic_guard I a
  have hx k := (hw k).target_mem
  obtain ⟨v,hv,hpath⟩ := reachable D N H hu hq hQ (fun k => ⟨(hx k).1.1,(hx k).2.1⟩)
    (hr.mono fun k h => (ha k).symm ▸ h)
  obtain ⟨b,hb,hsmall⟩ := hv.select hu (R n d)
  have ho k : w k ∘ L n d ∈ range (F.position A) ∧ F.offsetMap A (w k ∘ L n d) = w k ∘ R n d :=
    ⟨(hx k).1.1,(hx k).1.2.trans (ha k).symm⟩
  have hg := prime_graph D N hu ho
  have hzero := prime_branch D N hu ho hT (fun k => ht k (hx k).1)
    (B:=B) (fun k => mem_interior_iff_mem_nhds.mp (hx k).2.2)
  have hf := N.fibers_of_projection_drop (R n d) H hu hd
  refine ⟨b,hb,?_⟩
  filter_upwards [hpath,hsmall,hg,hzero,hf] with k hpath hs hg hz hf
  have h := hpath.target_mem
  have halg : ∀ i, IsAlgebraic ℚ ((v k ∘ R n d) i) := by
    obtain ⟨J,hJ,_,hj,_⟩ := hs
    letI := hJ
    exact fun i => (Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) (⟨_,hj i⟩ : J)).algHom J.val
  let c : A.offsets := ⟨v k ∘ R n d,he _ halg h.2.2.2.1⟩
  have hm : MapsTo (selectMap (L n d)) (regularPiece N H F q k (Q k)) (region F A (Q k) (B k)) :=
    fun y hy => ⟨⟨(hg y hy.1.1 hy.2.2.1).1,hy.2.1⟩,hz y hy.1.1⟩
  have hjoin := ((hw k).mono (hsub k)).trans
    ((hpath.map_continuousOn (selectMap (L n d)).continuous.continuousOn).mono hm.image_subset)
  exact ⟨c,_,hs,hjoin,plate_of_accumulation (a:=c) h.1.1 rfl h.2.2.1 hg hz (hf _ h.1 h.2.2.2.2)⟩

end Constrained
end ParallelField
end
end ZilberPink.Coordinates.ProjectiveModel.CoverProjection
