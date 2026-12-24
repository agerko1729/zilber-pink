import ZilberPink.Base
import ZilberPink.ConstantRankLeaves
import ZilberPink.PeriodBounds.Pfaffian
import ZilberPink.PeriodBounds.FlagLine
import ZilberPink.PeriodBounds.Periods
import ZilberPink.LocalPeriodBound

/-!
# Propagating immersed germs along fibers

At maximal differential rank the holomorphic constant-rank theorem
gives a family of slices. We keep immersion of the projected germ
and activity of a finite set of analytic tests.
-/

/-! ## Transporting an immersed germ between nearby fibers -/

namespace ZilberPink.ConstantRank

open Coordinates Module Function Filter
open scoped Topology
noncomputable section

variable {n b d : ℕ} {F : Type}
  [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
  {f : Vec n → F} {g : Vec d → Vec n}

/-- The vertical coordinate of the original germ translates to each nearby fiber. -/
private theorem fiber_family (hf : AnalyticAt ℂ f 0)
    (hr : ∀ᶠ y in 𝓝 0, finrank ℂ (fderiv ℂ f 0).toLinearMap.ker ≤
      finrank ℂ (fderiv ℂ f y).toLinearMap.ker)
    (hg : AnalyticAt ℂ g 0) (h₀ : g 0 = 0) (he : ∀ᶠ t in 𝓝 0, f (g t) = f 0) :
    ∃ H : Vec n × Vec d → Vec n, AnalyticAt ℂ H (0,0) ∧
      (∀ᶠ y in 𝓝 0, H (y,0) = y) ∧ (∀ᶠ t in 𝓝 0, H (0,t) = g t) ∧
      ∀ᶠ u in 𝓝 (0,0), f (H u) = f u.1 := by
  have hr' : ∀ᶠ y in 𝓝 0, finrank ℂ (fderiv ℂ f y).toLinearMap.range ≤
      finrank ℂ (fderiv ℂ f 0).toLinearMap.range := by
    filter_upwards [hr] with y hy
    have h := (fderiv ℂ f y).toLinearMap.finrank_range_add_finrank_ker
    have h' := (fderiv ℂ f 0).toLinearMap.finrank_range_add_finrank_ker
    omega
  obtain ⟨P, K, L, U, _, hL, hl, hu, _, hU, _⟩ := product_chart hf hr'
  let J := fun u : Vec n × Vec d => (P (f u.1), K u.1 + K (g u.2))
  have hJ : AnalyticAt ℂ J (0,0) :=
    (((P.analyticAt _).comp hf).comp_of_eq analyticAt_fst rfl).prod
      (((K.analyticAt _).comp analyticAt_fst).add (((K.analyticAt _).comp hg).comp_of_eq analyticAt_snd rfl))
  have hj : J (0,0) = (P (f 0), K 0) := by simp [J, h₀]
  let H := L ∘ J
  have hH : AnalyticAt ℂ H (0,0) := hL.comp_of_eq hJ hj
  have hcenter : ∀ᶠ y in 𝓝 0, H (y,0) = y := by
    simpa only [H, J, comp_apply, h₀, map_zero, add_zero] using hl
  refine ⟨H, hH, hcenter, ?_, ?_⟩
  · have ht : Tendsto g (𝓝 0) (𝓝 0) := by simpa only [h₀] using hg.continuousAt.tendsto
    filter_upwards [ht.eventually hl, he] with t ht heq
    simpa only [H, J, comp_apply, map_zero, zero_add, heq] using ht
  have ht : Tendsto H (𝓝 (0,0)) (𝓝 0) := by
    simpa only [hcenter.self_of_nhds] using hH.continuousAt.tendsto
  have ht' : Tendsto J (𝓝 (0,0)) (𝓝 (P (f 0), K 0)) := hj ▸ hJ.continuousAt.tendsto
  filter_upwards [ht.eventually hU, ht'.eventually hu, continuousAt_fst.eventually hU] with u h₁ h₂ h₃
  have hh : P (f (H u)) = P (f u.1) := congrArg Prod.fst h₂
  exact h₁.symm.trans ((congrArg U hh).trans h₃)

private theorem slice_derivative {H : Vec n × Vec d → Vec n} (hH : AnalyticAt ℂ H (0,0))
    (h₀ : H (0,0) = 0) (he : ∀ᶠ t in 𝓝 0, H (0,t) = g t)
    {p : Vec n → Vec b} (hp : AnalyticAt ℂ p 0) :
    Tendsto (fun y => fderiv ℂ (fun t => p (H (y,t))) 0) (𝓝 0) (𝓝 (fderiv ℂ (p ∘ g) 0)) := by
  let R := ContinuousLinearMap.inr ℂ (Vec n) (Vec d)
  have ha := hp.comp_of_eq hH h₀
  have hc : ContinuousAt (fun y : Vec n => (y, (0 : Vec d))) 0 :=
    continuousAt_id.prodMk continuousAt_const
  have hb : ContinuousAt (fun y => (fderiv ℂ (p ∘ H) (y,0)).comp R) 0 :=
    (ha.fderiv.continuousAt.comp_of_eq hc rfl).clm_comp continuousAt_const
  have hh : (fun y => (fderiv ℂ (p ∘ H) (y,0)).comp R) =ᶠ[𝓝 0]
      (fun y => fderiv ℂ (fun t => p (H (y,t))) 0) := by
    filter_upwards [hc.eventually ha.eventually_analyticAt] with y hy
    have hd : HasFDerivAt (fun t : Vec d => (y,t)) R 0 :=
      (hasFDerivAt_const y 0).prodMk (hasFDerivAt_id 0)
    exact (hy.differentiableAt.hasFDerivAt.comp _ hd).fderiv.symm
  have h : (fun t => p (H (0,t))) =ᶠ[𝓝 0] p ∘ g := he.mono fun _ ht => congrArg p ht
  rw [← h.fderiv_eq]
  exact (hb.congr_of_eventuallyEq hh.symm).tendsto

/-- Near a point of locally maximal differential rank, one can transport a
fiber germ while retaining an immersed projection and motion in finitely many maps. -/
theorem leaf_transfer {I : Type} [Finite I] {c : I → ℕ}
    {p : Vec n → Vec b} {a : ∀ i, Vec n → Vec (c i)}
    (hf : AnalyticAt ℂ f 0) (hp : AnalyticAt ℂ p 0) (ha : ∀ i, AnalyticAt ℂ (a i) 0)
    (hr : ∀ᶠ y in 𝓝 0, finrank ℂ (fderiv ℂ f 0).toLinearMap.ker ≤
      finrank ℂ (fderiv ℂ f y).toLinearMap.ker)
    (hg : AnalyticAt ℂ g 0) (h₀ : g 0 = 0) (he : ∀ᶠ t in 𝓝 0, f (g t) = f 0)
    (hi : Injective (fderiv ℂ (p ∘ g) 0)) (hm : ∀ i, fderiv ℂ (a i ∘ g) 0 ≠ 0) :
    ∀ᶠ y in 𝓝 0, ∃ G : Vec d → Vec n, AnalyticAt ℂ G 0 ∧ G 0 = y ∧
      (∀ᶠ t in 𝓝 0, f (G t) = f y) ∧ Injective (fderiv ℂ (p ∘ G) 0) ∧
      ∀ i, fderiv ℂ (a i ∘ G) 0 ≠ 0 := by
  obtain ⟨H, hH, hc, h, hh⟩ := fiber_family hf hr hg h₀ he
  have ht : Tendsto (fun y : Vec n => (y, (0 : Vec d))) (𝓝 0) (𝓝 (0,0)) :=
    continuousAt_id.prodMk continuousAt_const
  have hI := (slice_derivative hH hc.self_of_nhds h hp).eventually
    (ContinuousLinearMap.isOpen_injective.mem_nhds hi)
  have hM (i) : ∀ᶠ y in 𝓝 0, fderiv ℂ (fun t => a i (H (y,t))) 0 ≠ 0 :=
    (slice_derivative hH hc.self_of_nhds h (ha i)).eventually (eventually_ne_nhds (hm i))
  filter_upwards [ht.eventually hH.eventually_analyticAt, hc,
    ht.eventually (eventually_eventually_nhds.mpr hh), hI, eventually_all.mpr hM] with y hy hy₀ heq hiy hmy
  have hs : AnalyticAt ℂ (fun t : Vec d => (y,t)) 0 := analyticAt_const.prod analyticAt_id
  exact ⟨fun t => H (y,t), hy.comp hs, hy₀, hs.continuousAt.eventually heq, hiy, hmy⟩

end
end ZilberPink.ConstantRank

/-!
## Algebraic rank of a centered Pfaffian solution with regular parameters

On one smooth open piece write all derivatives in the same regular
tangent columns. Left multiplication by the centered solution affects
only the matrix part and is invertible near each center.
-/

namespace ZilberPink.Coordinates.HorizontalDimension
open Set Filter Module EndHodge Matrix Function
open scoped Topology Matrix.Norms.Elementwise
open private closed_det from ZilberPink.PeriodBounds.Forms
noncomputable section

variable {B : ModelObj} {r n d l : ℕ}

private theorem closed_rank {D : B.X → Matrix (Fin n) (Fin d) ℂ}
    (hD : ∀ i j, Scalar B (fun x => D x i j)) (k : ℕ) : IsClosed {x | (D x).rank ≤ k} := by
  have h (x) : (D x).rank ≤ k ↔ ∀ (s : Fin (k+1) → Fin n) (t : Fin (k+1) → Fin d),
      ((D x).submatrix s t).det = 0 := by
    rw [← not_lt, ← Nat.add_one_le_iff, FlagRank.rank_iff_minor]
    simp only [not_exists,not_not]
  simp_rw [h,setOf_forall]
  exact isClosed_iInter fun s => isClosed_iInter fun t =>
    closed_det (B := B) (fun y => (D y).submatrix s t) (fun i j => hD (s i) (t j))

private def columns (R : Fin d → Mat r) (S : Fin d → Vec l) : Matrix (Fin (r*r+l)) (Fin d) ℂ :=
  fun i j => Fin.append (pack (R j)) (S j) i

private theorem nullity_columns (G : Vec d →ₗ[ℂ] Mat r × Vec l) {C : Mat r} (hC : C.det ≠ 0)
    (R : Fin d → Mat r) (S : Fin d → Vec l) (h : ∀ j, G (Pi.single j 1) = (C * R j,S j)) :
    finrank ℂ G.ker + (columns R S).rank = d := by
  let L : Vec (r*r+l) →ₗ[ℂ] Mat r × Vec l :=
    ((LinearMap.mulLeft ℂ C).comp ((unpackEquiv r).toLinearMap.comp
      (LinearMap.funLeft ℂ ℂ (Fin.castAdd l)))).prod (LinearMap.funLeft ℂ ℂ (Fin.natAdd (r*r)))
  have hi : Injective L := by
    intro v w he
    have ha : C * unpack (v ∘ Fin.castAdd l) = C * unpack (w ∘ Fin.castAdd l) := congrArg Prod.fst he
    have hb := congrArg (fun A => C⁻¹ * A) ha
    simp only [←mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hC),one_mul] at hb
    have hc : v ∘ Fin.castAdd l = w ∘ Fin.castAdd l := (unpackEquiv r).injective hb
    have hd : v ∘ Fin.natAdd (r*r) = w ∘ Fin.natAdd (r*r) := congrArg Prod.snd he
    exact funext (Fin.addCases (congrFun hc) (congrFun hd))
  let D := columns R S
  have he : G = L.comp D.mulVecLin := by
    apply (Pi.basisFun ℂ (Fin d)).ext
    intro j
    rw [Pi.basisFun_apply,h]
    change (C * R j,S j) = L (D.mulVec (Pi.single j 1))
    rw [mulVec_single_one]
    change _ = (C * unpack (Fin.append (pack (R j)) (S j) ∘ Fin.castAdd l),
      Fin.append (pack (R j)) (S j) ∘ Fin.natAdd (r*r))
    simp [Function.comp_def,unpack_pack]
  have hk : G.ker = D.mulVecLin.ker := by
    rw [he]
    ext z
    exact map_eq_zero_iff L hi
  have hd := D.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi,Fintype.card_fin,←hk,add_comm] at hd
  exact hd

variable {U : B.X → B.X → Mat r} {u : Fin n → B.X → ℂ} {A : B.X → Fin n → Mat r}
  {p : B.X → Vec l}

private theorem Pfaffian.rank_columns (h : Pfaffian B U u A) (hp : ScalarVec B p)
    {v : Fin d → Fin n → B.X → ℂ} {w : Fin d → Fin l → B.X → ℂ}
    (hv : ∀ k i, Scalar B (v k i)) (hw : ∀ k i, Scalar B (w k i))
    (hq : ∀ x, ∃ Q : B.M.LocalPlot univ x d, ∀ᶠ t in 𝓝 0, ∀ k,
      (∀ i, fderiv ℂ (u i ∘ Q.g) t (Pi.single k 1) = v k i (Q.g t)) ∧
      (∀ i, fderiv ℂ (fun s => p (Q.g s) i) t (Pi.single k 1) = w k i (Q.g t))) :
    ∃ H : B.X → ℕ, (∀ k, IsClosed {y | H y ≤ k}) ∧ ∀ y, ∃ W : B.M.LocalPlot univ y d,
      let f := fun t => (U y (W.g t), p (W.g t))
      AnalyticAt ℂ f 0 ∧ ∀ᶠ t in 𝓝 0, finrank ℂ (fderiv ℂ f t).toLinearMap.ker + H (W.g t) = d := by
  let R := fun y k => ∑ i, v k i y • A y i
  let S := fun y k i => w k i y
  let D := fun y => columns (R y) (S y)
  have hR : RegularColumns B R := by
    intro k a b
    change Scalar B (fun y => R y k a b)
    simp only [R,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    exact Scalar.sum _ fun i _ => (hv k i).mul (h.matrix i a b)
  have hD (i j) : Scalar B (fun y => D y i j) := by
    induction i using Fin.addCases
    · simp only [D,columns,Fin.append_left]
      exact hR _ _ _
    · simp only [D,columns,Fin.append_right]
      exact hw _ _
  refine ⟨fun y => (D y).rank,closed_rank hD,fun y => ?_⟩
  obtain ⟨W,hW⟩ := hq y
  obtain ⟨hU,hf⟩ := h.equation W.g W.plot
  rw [W.center] at hU hf
  have hP : AnalyticAt ℂ (p ∘ W.g) 0 := analyticAt_pi_iff.mpr fun i => (hp i).analytic W.plot
  have hn : ∀ᶠ t in 𝓝 0, (U y (W.g t)).det ≠ 0 :=
    (continuous_id.matrix_det.continuousAt.comp hU.continuousAt).eventually_ne (by simp [W.center,h.origin])
  refine ⟨W,hU.prod hP,?_⟩
  filter_upwards [hW,hf,hn,hU.eventually_analyticAt,hP.eventually_analyticAt] with t ht he hn hU hP
  apply nullity_columns _ hn (R (W.g t)) (S (W.g t))
  intro k
  have hder := (hU.differentiableAt.hasFDerivAt.prodMk hP.differentiableAt.hasFDerivAt).fderiv
  change fderiv ℂ (fun s => ((U y ∘ W.g) s,(p ∘ W.g) s)) t (Pi.single k 1) = _
  refine (DFunLike.congr_fun hder (Pi.single k 1)).trans ?_
  apply Prod.ext
  · change fderiv ℂ (U y ∘ W.g) t (Pi.single k 1) = _
    rw [he]
    simp only [R,(ht k).1,Function.comp_apply]
  funext i
  have h := (ht k).2 i
  change fderiv ℂ (fun s => (p ∘ W.g) s i) t (Pi.single k 1) = _ at h
  rw [fderiv_apply hP.differentiableAt] at h
  exact h

/-- On a nonempty smooth open piece the rank of the centered solution
together with the regular parameters is given by one algebraic rank
function. Its bounded rank sets are Zariski closed. -/
theorem Pfaffian.patch_rank (h : Pfaffian B U u A) (hp : ScalarVec B p) (Z : Subvariety B.X) :
    ∃ (Q : Patch B Z) (H : Q.piece.B.X → ℕ), (∀ k, IsClosed {y | H y ≤ k}) ∧
      ∀ y, ∃ W : Q.piece.B.M.LocalPlot univ y (Order.height Z).toNat,
        let f := fun t => (U (Q.piece.val y) (Q.piece.val (W.g t)), p (Q.piece.val (W.g t)))
        AnalyticAt ℂ f 0 ∧ ∀ᶠ t in 𝓝 0, finrank ℂ (fderiv ℂ f t).toLinearMap.ker + H (W.g t) =
          (Order.height Z).toNat := by
  let b := Fin.append u (fun i y => p y i)
  have hb (i) : Scalar B (b i) := by
    induction i using Fin.addCases
    · simp only [b,Fin.append_left]
      exact h.coord _
    · simp only [b,Fin.append_right]
      exact hp _
  obtain ⟨Q,v,hv,hw⟩ := exists_columns Z hb
  refine ⟨Q,(h.pullback Q.piece.regular).rank_columns (hp.comp Q.piece.regular)
    (fun k i => hv k (Fin.castAdd l i)) (fun k i => hv k (Fin.natAdd n i)) ?_⟩
  intro x
  obtain ⟨W,hW⟩ := hw x
  refine ⟨W,?_⟩
  filter_upwards [hW] with t ht k
  refine ⟨fun i => ?_,fun i => ?_⟩
  · simpa only [b,Fin.append_left,Function.comp_def] using ht k (Fin.castAdd l i)
  simpa only [b,Fin.append_right,Function.comp_def] using ht k (Fin.natAdd n i)

end
end ZilberPink.Coordinates.HorizontalDimension

/-!
## Restricting a first integral to an analytic fiber

The system need not be globally trivial. If a centered flat frame
is constant along an analytic germ in a sufficiently small chart,
the frame based at that germ's own center is the identity there.
-/

namespace ZilberPink.Coordinates.HorizontalDimension
open Set Filter Matrix
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B : ModelObj} {n r d e : ℕ} {U : B.X → B.X → Mat r}
  {u : Fin n → B.X → ℂ} {A : B.X → Fin n → Mat r}
  (h : Pfaffian B U u A)

theorem Pfaffian.constant_leaf (h : Pfaffian B U u A) {g : Vec e → B.X} (hg : B.M.Plot g)
    (hz : ∀ᶠ t in 𝓝 0, ∀ v, ∑ i, fderiv ℂ (u i ∘ g) t v • A (g t) i = 0) :
    ∀ᶠ t in 𝓝 0, U (g 0) (g t) = 1 := by
  let F := U (g 0) ∘ g
  obtain ⟨ha,hd⟩ := h.equation g hg
  have he : ∀ᶠ t in 𝓝 0, fderiv ℂ F t = 0 := by
    filter_upwards [hz,hd] with t ht hd
    exact ContinuousLinearMap.ext fun v => (hd v).trans (by rw [ht v,mul_zero];rfl)
  obtain ⟨R,hR,hb⟩ := Metric.mem_nhds_iff.mp (ha.eventually_analyticAt.and he)
  filter_upwards [Metric.ball_mem_nhds 0 hR] with t ht
  have hh : F t = F 0 := Metric.isOpen_ball.is_const_of_fderiv_eq_zero (convex_ball _ _).isPreconnected
    (fun _ hy => (hb hy).1.differentiableAt.differentiableWithinAt) (fun _ hy => (hb hy).2)
    ht (Metric.mem_ball_self hR)
  exact hh.trans (h.origin _)

theorem Pfaffian.subleaf (h : Pfaffian B U u A) {g : Vec d → B.X} (hg : B.M.Plot g) :
    ∀ᶠ s in 𝓝 0, ∀ b : Vec e → Vec d, AnalyticAt ℂ b 0 → b 0 = s →
      (∀ᶠ t in 𝓝 0, U (g 0) (g (b t)) = U (g 0) (g s)) →
      B.M.Plot (g ∘ b) ∧ ∀ᶠ t in 𝓝 0, U (g s) (g (b t)) = 1 := by
  let F := U (g 0) ∘ g
  obtain ⟨ha,he⟩ := h.equation g hg
  have hu : ∀ᶠ s in 𝓝 0, (F s).det ≠ 0 :=
    (continuous_id.matrix_det.continuousAt.comp ha.continuousAt).eventually_ne (by simp [h.origin])
  have hc := eventually_all.mpr fun i => ((h.coord i).analytic hg).eventually_analyticAt
  filter_upwards [(he.and (ha.eventually_analyticAt.and hc)).eventually_nhds,hu,hg.eventually_plot]
    with s hs hu hplot b hb hb₀ hF
  subst s
  have hp := hplot.comp_at hb
  refine ⟨hp,h.constant_leaf hp ?_⟩
  filter_upwards [hb.continuousAt.tendsto.eventually hs,hF.eventually_nhds,hb.eventually_analyticAt]
    with t ht hF hb v
  have hh : F ∘ b =ᶠ[𝓝 t] fun _ => F (b 0) := hF
  have hd := ((ht.2.1.differentiableAt.hasFDerivAt.comp t hb.differentiableAt.hasFDerivAt).congr_of_eventuallyEq hh.symm).unique
    (hasFDerivAt_const (𝕜 := ℂ) (F (b 0)) t)
  have h' := DFunLike.congr_fun hd v
  change fderiv ℂ F (b t) (fderiv ℂ b t v) = 0 at h'
  replace h' := (ht.1 (fderiv ℂ b t v)).symm.trans h'
  rw [show (U (g 0) ∘ g) (b t) = F (b 0) from hh.eq_of_nhds] at h'
  have he (i) : fderiv ℂ (u i ∘ g ∘ b) t v = fderiv ℂ (u i ∘ g) (b t) (fderiv ℂ b t v) :=
    DFunLike.congr_fun (fderiv_comp t (ht.2.2 i).differentiableAt hb.differentiableAt) v
  simp only [he,Function.comp_apply]
  simpa only [←Matrix.mul_assoc,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hu),one_mul,mul_zero] using
    congrArg (fun M => (F (b 0))⁻¹ * M) h'

end
end ZilberPink.Coordinates.HorizontalDimension

/-! ## Germs of a first integral with a moving projection -/

namespace ZilberPink.Coordinates.HorizontalDimension
open Set Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B C : ModelObj} {n r d e l : ℕ} {I : Type} {c : I → ℕ}

structure MovingLeaf (U : B.X → B.X → Mat r) (p : B.X → Vec l)
    (f : B.X → C.X) (a : ∀ i, B.X → Vec (c i)) (g : Vec d → B.X) : Prop where
  plot : B.M.Plot g
  immersion : Immersive (B := C) (f ∘ g)
  horizontal : ∀ᶠ t in 𝓝 0, U (g 0) (g t) = 1
  parameter : ∀ᶠ t in 𝓝 0, p (g t) = p (g 0)
  active : ∀ i, fderiv ℂ (a i ∘ g) 0 ≠ 0

namespace MovingLeaf
variable {U : B.X → B.X → Mat r} {u : Fin n → B.X → ℂ} {A : B.X → Fin n → Mat r}
  {p : B.X → Vec l} {f : B.X → C.X} {a : ∀ i, B.X → Vec (c i)} {g : Vec d → B.X}

theorem recenter [Finite I] (h : MovingLeaf (B := B) (C := C) U p f a g)
    (hs : Pfaffian B U u A) (hf : B.M.RegularInCharts C.M f)
    (ha : ∀ i, AnalyticAt ℂ (a i ∘ g) 0) :
    ∀ᶠ s in 𝓝 0, MovingLeaf (B := B) (C := C) U p f a (fun t => g (s+t)) := by
  have ht := eventually_all.mpr (fun i => (ha i).fderiv.continuousAt.eventually_ne (h.active i))
  filter_upwards [h.plot.eventually_plot,h.immersion.recenter (hf.preservesPlots h.plot),
    hs.recenter h.plot h.horizontal,h.parameter.eventually_nhds,ht] with s hh hi hu hp ha
  have hb : Tendsto (fun t : Vec d => s+t) (𝓝 0) (𝓝 s) := by
    simpa using (continuous_const_add s).tendsto (0 : Vec d)
  refine ⟨hh,hi,by simpa only [add_zero] using hu,?_,fun i => ?_⟩
  · filter_upwards [hb.eventually hp] with t ht
    exact ht.trans (by simpa only [add_zero] using hp.self_of_nhds.symm)
  change fderiv ℂ (fun t => (a i ∘ g) (s+t)) 0 ≠ 0
  rw [fderiv_comp_add_left,add_zero]
  exact ha i

/-- At a local maximum of the rank, nearby centers admit germs of the
same dimension with all the specified projections still moving. -/
theorem propagate [Finite I] (h : MovingLeaf (B := B) (C := C) U p f a g)
    (hs : Pfaffian B U u A) (hf : B.M.RegularInCharts C.M f)
    (Q : B.M.LocalPlot univ (g 0) e) (ha : ∀ i, AnalyticAt ℂ (a i ∘ Q.g) 0)
    (hF : AnalyticAt ℂ (fun t => (U (g 0) (Q.g t),p (Q.g t))) 0)
    (hr : ∀ᶠ t in 𝓝 0,
      Module.finrank ℂ (fderiv ℂ (fun t => (U (g 0) (Q.g t),p (Q.g t))) 0).toLinearMap.ker ≤
      Module.finrank ℂ (fderiv ℂ (fun t => (U (g 0) (Q.g t),p (Q.g t))) t).toLinearMap.ker) :
    B.M.Near (g 0) (fun y => ∃ k : Vec d → B.X, k 0 = y ∧ MovingLeaf (B := B) (C := C) U p f a k) := by
  let b := Q.q ∘ B.M.chart Q.j ∘ g
  have hb₀ : b 0 = 0 := Q.origin
  have hb : AnalyticAt ℂ b 0 :=
    Q.analytic.comp_of_eq (h.plot.analytic_chart (Q.recovers.self (mem_univ _)).1) rfl
  have he : Q.g ∘ b =ᶠ[𝓝 0] g := (h.plot.eventually_of_near Q.recovers).mono fun _ ht => (ht (mem_univ _)).2
  obtain ⟨j,hj,hi⟩ := h.immersion
  let P := C.M.chart j ∘ f
  have hj' : C.M.rep (f (Q.g 0)) j ≠ 0 := by rw [Q.center];exact hj
  have hp : AnalyticAt ℂ (P ∘ Q.g) 0 := (hf.preservesPlots Q.plot).analytic_chart hj'
  have h₁ : Function.Injective (fderiv ℂ ((P ∘ Q.g) ∘ b) 0) := by
    have he' : (P ∘ Q.g) ∘ b =ᶠ[𝓝 0] C.M.chart j ∘ f ∘ g := he.fun_comp P
    rw [he'.fderiv_eq]
    exact hi
  have h₂ (i) : fderiv ℂ ((a i ∘ Q.g) ∘ b) 0 ≠ 0 := by
    have he' : (a i ∘ Q.g) ∘ b =ᶠ[𝓝 0] a i ∘ g := he.fun_comp (a i)
    rw [he'.fderiv_eq]
    exact h.active i
  let F := fun t => (U (g 0) (Q.g t), p (Q.g t))
  have hh : ∀ᶠ t in 𝓝 0, F (b t) = F 0 := by
    filter_upwards [he,h.horizontal,h.parameter] with t ht hu hp
    change Q.g (b t) = g t at ht
    simp only [F,ht,Q.center,hu,hp,hs.origin]
  have hT := ConstantRank.leaf_transfer hF hp ha hr hb hb₀ hh h₁ h₂
  have hj'' := (hf.preservesPlots Q.plot).eventually_of_near (C.M.near_of_isOpen (C.M.isOpen_chartDomain j) hj')
  have hq : ∀ᶠ s in 𝓝 0, ∃ k : Vec d → B.X,
      k 0 = Q.g s ∧ MovingLeaf (B := B) (C := C) U p f a k := by
    filter_upwards [hT,hj'',hs.subleaf (e := d) Q.plot] with s ht hj hs
    obtain ⟨G,hG,h₀,hh,hi,hm⟩ := ht
    subst s
    have hU : ∀ᶠ t in 𝓝 0, U (Q.g 0) (Q.g (G t)) = U (Q.g 0) (Q.g (G 0)) := by
      rw [Q.center]
      exact hh.mono fun _ ht => congrArg Prod.fst ht
    obtain ⟨hg,hu⟩ := hs G hG rfl hU
    exact ⟨Q.g ∘ G,rfl,hg,⟨j,hj,hi⟩,hu,hh.mono (fun _ ht => congrArg Prod.snd ht),hm⟩
  exact (Q.near_recenter hq).mono fun y hy => by
    obtain ⟨he,hg,_⟩ := hy (mem_univ y)
    exact hg ▸ he

end MovingLeaf
end
end ZilberPink.Coordinates.HorizontalDimension
