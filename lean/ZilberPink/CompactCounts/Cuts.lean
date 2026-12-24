import ZilberPink.CompactCounts.Chart
import ZilberPink.CompactCounts.Interpolation
import ZilberPink.CompactCounts.Vertical

/-! # Encoding polynomial relations by bounded coefficients -/

namespace ZilberPink.Coordinates.HorizontalDimension.Cuts

open IncidenceCount Set MvPolynomial Module Filter ComplexGerms
open scoped Topology
open private PM Key equation represent from ZilberPink.PointBounds.Incidence
noncomputable section

variable {I : Type} {n s q b : ℕ}

def Relations (q b : ℕ) (v : I → Vec s) : Prop :=
  ∀ J, q < J.card → Dependent v b J

def size (s b : ℕ) : ℕ := finrank ℂ (Key s b → ℂ)

private def entries (s b : ℕ) : Vec (size s b) ≃L[ℂ] (Key s b → ℂ) :=
  (finBasis ℂ (Key s b → ℂ)).equivFun.toContinuousLinearEquiv.symm

def roots (t : Vec (size s b)) : Set (Vec s) :=
  {x | ∀ K, eval x (equation b (entries s b t) K) = 0}

def Good (q : ℕ) (t : Vec (size s b)) : Prop := Relations q b (fun x : roots t => x.val)

theorem Good.dim {t : Vec (size s b)} (h : Good q t) {l : Filter I} {f : I → Vec s}
    (he : ∀ᶠ i in l, f i ∈ roots t) : DimAtMost l f q := by
  refine ⟨_,he,b,fun J hJ => ?_⟩
  obtain ⟨p,hp,hd,hv,hz⟩ := h J hJ
  exact ⟨p,hp,hd,hv,fun y => hz ⟨f y.val,y.property⟩⟩

private theorem roots_smul (t : Vec (size s b)) {a : ℂ} (h : a ≠ 0) : roots (a • t) = roots t := by
  ext x
  change (∀ J, _ = 0) ↔ (∀ J, _ = 0)
  have he (J) : eval x (equation b (entries s b (a • t)) J) =
      a * eval x (equation b (entries s b t) J) := by
    simp only [equation,map_smul,Pi.smul_apply,smul_eq_mul,map_sum,map_mul,eval_C,
      Finset.mul_sum, mul_assoc]
  simp only [he, mul_eq_zero, h, false_or]

theorem Relations.represented {w : I → Vec s} {d : ℕ} (hr : Relations d b w) :
    ∃ t : Vec (size s b), ‖t‖ ≤ 1 ∧ Good d t ∧ ∀ i, w i ∈ roots t := by
  classical
  have he (K : Finset (Fin s)) : ∃ q : PM s b, (d < K.card → q.val ≠ 0 ∧ q.val.vars ⊆ K) ∧
      ∀ i, eval (w i) q.val = 0 := by
    by_cases hK : d < K.card
    · obtain ⟨q,hq,hd,hv,hz⟩ := hr K hK
      exact ⟨⟨q,(mem_restrictTotalDegree ..).mpr hd⟩,fun _ => ⟨hq,hv⟩,hz⟩
    exact ⟨0,fun h => (hK h).elim,by simp⟩
  choose P hP hz using he
  obtain ⟨u,hu⟩ := represent b P
  let t := (entries s b).symm u
  have ht : ∀ J, equation b (entries s b t) J = (P J).val := by
    simpa only [t,ContinuousLinearEquiv.apply_symm_apply] using hu
  have hg : Good d t := by
    intro J hJ
    refine ⟨(P J).val,(hP J hJ).1,(mem_restrictTotalDegree ..).mp (P J).property,(hP J hJ).2,fun y => ?_⟩
    rw [← ht]
    exact y.property J
  have hv : ∀ i, w i ∈ roots t := fun i J => by rw [ht]; exact hz J i
  by_cases he : ‖t‖ ≤ 1
  · exact ⟨t,he,hg,hv⟩
  have hp : 0 < ‖t‖ := zero_lt_one.trans (lt_of_not_ge he)
  let r : ℂ := (‖t‖ : ℂ)⁻¹
  have hr : r ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hp.ne')
  refine ⟨r • t,?_,?_,?_⟩
  · simp [r,norm_smul,hp.ne']
  · unfold Good
    rwa [roots_smul t hr]
  rwa [roots_smul t hr]

theorem roots_equations {w : Vec n → Vec s} (hw : AnalyticAt ℂ w 0) (t : Vec (size s b)) :
    ZerosAt {y : Vec (size s b) × Vec n | w y.2 ∈ roots (t + y.1)} 0 := by
  classical
  let f : Finset (Fin s) → Vec (size s b) × Vec n → ℂ :=
    fun J y => eval (w y.2) (equation b (entries s b (t + y.1)) J)
  have ha : AnalyticAt ℂ (fun y : Vec (size s b) × Vec n => entries s b (t+y.1)) 0 :=
    ((entries s b).toContinuousLinearMap.analyticAt _).comp (analyticAt_const.add analyticAt_fst)
  have hz : AnalyticAt ℂ (fun y : Vec (size s b) × Vec n => w y.2) 0 :=
    hw.comp_of_eq analyticAt_snd rfl
  have hf (J) : AnalyticAt ℂ (f J) 0 := by
    unfold f equation
    simp only [map_sum,map_mul,eval_C]
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      (analyticAt_pi_iff.mp ha _).mul (AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp hz) _)
  refine ⟨Finset.univ.image f,?_,?_⟩
  · rintro _ hh
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hh
    exact hf j
  exact .of_forall fun _ => by simp only [Finset.forall_mem_image,Finset.mem_univ,true_implies]; rfl

end
end ZilberPink.Coordinates.HorizontalDimension.Cuts

/-! ## Combining power bounds for finite samples -/

namespace ZilberPink.Coordinates.HorizontalDimension.Cuts
open Filter Set
open scoped Topology
noncomputable section

variable {I J : Type} {E : Finset I} {e q b n s j m : ℕ} {l : Filter I} {S : Set I}

def PowerBound (P : ℝ → Finset I → Prop) (e : ℕ) (S : Set I) : Prop :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ H ≥ B, ∀ E : Finset I, (∀ i ∈ E, i ∈ S) → P H E →
    (E.card : ℝ) ≤ B*H^e

theorem card_cover (K : Finset J) (D : J → Finset I)
    (hc : ∀ i∈E, ∃ j∈K, i∈D j) {a : ℝ} (hb : ∀ j∈K, ((D j).card : ℝ) ≤ a) :
    (E.card : ℝ) ≤ K.card * a := by
  classical
  have hu : E ⊆ K.biUnion D := fun i hi => Finset.mem_biUnion.mpr (hc i hi)
  have ht : (E.card : ℝ) ≤ ∑ j∈K, ((D j).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hu).trans Finset.card_biUnion_le
  simpa using ht.trans (Finset.sum_le_sum hb)

theorem PowerBound.of_ultra {P : ℝ → Finset I → Prop} (hm : ∀ H E D, D ⊆ E → P H E → P H D)
    (h : ∀ L : Ultrafilter I, (L : Filter I) ≤ l → ∃ U ∈ L, PowerBound P e U) :
    ∃ U ∈ l, PowerBound P e U := by
  classical
  let A := {U : Set I // PowerBound P e U}
  obtain ⟨K,hK⟩ := finite_cover_of_ultra l (fun a : A => a.val) (by
    intro L hL
    obtain ⟨U,hu,hP⟩ := h L hL
    exact ⟨⟨U,hP⟩,hu⟩)
  choose C hC hc using fun a : A => a.property
  let B := ∑ a∈K, C a
  have hB : 0 ≤ B := Finset.sum_nonneg fun i _ => zero_le_one.trans (hC i)
  let M := max 1 (max B (K.card*B))
  refine ⟨_,hK,M,le_max_left ..,fun H hH E hE he => ?_⟩
  have hpos : 0 ≤ H^e := pow_nonneg (zero_le_one.trans ((le_max_left ..).trans hH)) _
  let D := fun a : A => E.filter (fun i => i ∈ a.val)
  have ht : (E.card : ℝ) ≤ K.card * (B*H^e) := by
    apply card_cover K D
    · intro i hi
      obtain ⟨a,ha,hx⟩ := hE i hi
      exact ⟨a,ha,Finset.mem_filter.mpr ⟨hi,hx⟩⟩
    intro a ha
    have hh : C a ≤ B := Finset.single_le_sum (fun i _ => zero_le_one.trans (hC i)) ha
    have h₁ : C a ≤ H := (hh.trans ((le_max_left ..).trans (le_max_right ..))).trans hH
    exact (hc a H h₁ (D a) (fun _ hi => (Finset.mem_filter.mp hi).2)
      (hm H E _ (Finset.filter_subset _ _) he)).trans (mul_le_mul_of_nonneg_right hh hpos)
  rw [← mul_assoc] at ht
  exact ht.trans (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) hpos)

def cost : ℕ → ℕ
  | 0 => 0
  | k+1 => if k = 0 then 0 else 4*(k+1)+4 + cost k

def Eligible (m q : ℕ) (v : I → Vec j) (w : I → Vec s) (H : ℝ) (E : Finset I) : Prop :=
  (1 < q → ∀ i∈E, BoundedRatios (w i) (H^m)) ∧ InjOn v E

def Single (a : I → J) (E : Finset I) : Prop := ∀ i∈E, ∀ j∈E, a i = a j

theorem Eligible.mono {v : I → Vec j} {w : I → Vec s} {H : ℝ} (h : Eligible m q v w H E)
    {D : Finset I} (hd : D ⊆ E) : Eligible m q v w H D :=
  ⟨fun k i hi => h.1 k i (hd hi), h.2.mono hd⟩

def Uniform (S : Set (Vec n)) (v : Vec n → Vec j) (w : Vec n → Vec s) (m q b : ℕ) : Prop :=
  ∃ U ∈ 𝓝 (0 : Vec n), ∃ B : ℝ, 1 ≤ B ∧ ∀ H ≥ B, ∀ {I : Type} (x : I → Vec n) (E : Finset I),
    (∀ i∈E, x i ∈ S ∩ U) → Eligible m q (v ∘ x) (w ∘ x) H E →
    Relations q b (fun i : E => w (x i.val)) → (E.card : ℝ) ≤ B*H^(cost q)

end
end ZilberPink.Coordinates.HorizontalDimension.Cuts

/-! ## Counting in analytic families with arbitrary complex parameters -/

namespace ZilberPink.Coordinates.HorizontalDimension
open Set Filter
open scoped Topology
noncomputable section
variable {n s j k : ℕ}

/-- Only germs with fixed parameter enter the dimension comparison.
The parameter does not participate in the rational height cutoff. -/
structure FiberRank (S W : Set (Vec n)) (v : Vec n → Vec j) (w : Vec n → Vec s)
    (p : Vec n → Vec k) : Prop where
  sub : S ⊆ W
  equations : ComplexGerms.ZerosAt W 0
  projection : AnalyticAt ℂ v 0
  witness : AnalyticAt ℂ w 0
  parameter : AnalyticAt ℂ p 0
  constant : ∀ {d q : ℕ} {g : Vec d → Vec n}, AnalyticAt ℂ g 0 → g 0 ∈ S →
    (∀ᶠ t in 𝓝 0, g t ∈ W) → Function.Injective (fderiv ℂ g 0) →
    (∀ᶠ t in 𝓝 0, p (g t) = p (g 0)) → DimAtMost (𝓝 0) (w ∘ g) q → q ≤ d →
    ∀ᶠ t in 𝓝 0, v (g t) = v (g 0)

namespace Cuts

def FiberUniform (S : Set (Vec n)) (v : Vec n → Vec j) (w : Vec n → Vec s)
    (p : Vec n → Vec k) (m q b : ℕ) : Prop :=
  ∃ U ∈ 𝓝 (0 : Vec n), ∃ B : ℝ, 1 ≤ B ∧ ∀ H ≥ B, ∀ {I : Type} (x : I → Vec n) (E : Finset I),
    (∀ i∈E, x i ∈ S ∩ U) → Single (p ∘ x) E → Eligible m q (v ∘ x) (w ∘ x) H E →
    Relations q b (fun i : E => w (x i.val)) → (E.card : ℝ) ≤ B*H^(cost q)

theorem Single.mono {I J : Type} {a : I → J} {E A : Finset I} (h : Single a E)
    (ha : A ⊆ E) : Single a A :=
  fun i hi j hj => h i (ha hi) j (ha hj)

end Cuts
end
end ZilberPink.Coordinates.HorizontalDimension

/-! ## Counting a projection on the fibers of polynomial cuts -/

namespace ZilberPink.Coordinates.HorizontalDimension.Cuts
open Set Filter Weierstrass ComplexGerms
open scoped Topology
noncomputable section
variable {I : Type} {l : Filter I} {n s j m q b d o : ℕ} {p : Vec n → Vec o}
  {S W : Set (Vec n)} {v : Vec n → Vec j} {w : Vec n → Vec s}

private theorem stationary (h : FiberRank S W v w p)
    {g : Vec d → Vec n} {u : Vec d} (hg : AnalyticAt ℂ g u)
    (he : g u ∈ S) (F : Vec n →L[ℂ] Vec d)
    {a : Vec (size s b)} (ha : Good q a)
    (hr : ∀ᶠ t in 𝓝 u, F (g t) = t ∧ g t ∈ W ∧ w (g t) ∈ roots a)
    (hp : ∀ᶠ t in 𝓝 u, p (g t) = p (g u)) (hd : q ≤ d ∨ d = 0) : ∀ᶠ t in 𝓝 u, v (g t) = v (g u) := by
  rcases hd with hd | rfl
  swap
  · exact .of_forall fun t => congrArg (v ∘ g) (Subsingleton.elim t u)
  let k := fun t => g (u + t)
  have hk : AnalyticAt ℂ k 0 := hg.comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero _)
  have h₀ : k 0 = g u := by simp [k]
  have ht : Tendsto (fun t : Vec d => u+t) (𝓝 0) (𝓝 u) := by simpa using (continuous_const_add u).tendsto 0
  have he' := ht.eventually hr
  have heq : F ∘ k =ᶠ[𝓝 0] fun t => u+t := he'.mono fun _ h => h.1
  have hi : Function.Injective (fderiv ℂ k 0) := by
    have hD : F.comp (fderiv ℂ k 0) = ContinuousLinearMap.id ℂ (Vec d) := by
      apply HasFDerivAt.unique (F.hasFDerivAt.comp _ hk.differentiableAt.hasFDerivAt)
      exact ((hasFDerivAt_id _).const_add u).congr_of_eventuallyEq heq
    exact Function.LeftInverse.injective (show Function.LeftInverse F (fderiv ℂ k 0) from
      fun x => DFunLike.congr_fun hD x)
  have hv := h.constant hk (h₀.symm ▸ he) (he'.mono fun _ h => h.2.1) hi
    (by rw [h₀]; exact ht.eventually hp) (ha.dim (he'.mono fun _ h => h.2.2)) hd
  have hsub : Tendsto (fun t : Vec d => t-u) (𝓝 u) (𝓝 0) := by
    simpa only [sub_self] using (show Tendsto (fun t : Vec d => t) (𝓝 u) (𝓝 u) from tendsto_id).sub_const u
  simpa [k] using hsub.eventually hv

def fiber (W : Set (Vec n)) (w : Vec n → Vec s) (c : Vec (size s b)) :=
  {z : Vec (size s b) × Vec n | z.2 ∈ W ∧ w z.2 ∈ roots (c + z.1)}

theorem fiber_equations (h : FiberRank S W v w p) (c : Vec (size s b)) :
    ZerosAt (fiber W w c) 0 :=
  (h.equations.preimage analyticAt_snd rfl).inter (roots_equations h.witness c)

theorem sheet_bound (h : FiberRank S W v w p)
    (ih : ∀ q' < q, ∀ b', FiberUniform S v w p m q' b')
    {u : ℕ} {x : I → Vec n} {a : I → Vec u} {c : I → Vec (size s b)}
    {V : Set (Vec u × Vec n)} (T : Sheets l a x V) (hx : Tendsto x l (𝓝 0))
    (hs : ∀ᶠ i in l, x i ∈ S ∧ Good q (c i))
    (hV : ∀ i y, (a i,y) ∈ V → (y ∈ W ∧ w y ∈ roots (c i)) ∧ p y = p (x i))
    (ha : ∀ i j, a i = a j → p (x i) = p (x j)) :
    ∃ U ∈ l, PowerBound (fun H E => Single a E ∧ Eligible m q (v ∘ x) (w ∘ x) H E)
      (cost q) U := by
  by_cases hd : q ≤ T.d ∨ T.d = 0
  · have hc : ∀ᶠ i in l, ∀ᶠ t in 𝓝 (T.free (x i)), v (T.path i t) = v (x i) := by
      filter_upwards [hs,T.lift] with i hs hl
      have hh := stationary h hl.1 (hl.2.1.symm ▸ hs.1) T.free hs.2
        (hl.2.2.mono fun t ht => ⟨ht.1,(hV _ _ ht.2).1⟩)
        (hl.2.2.mono fun t ht => (hV _ _ ht.2).2.trans (congrArg p hl.2.1).symm) hd
      rwa [hl.2.1] at hh
    obtain ⟨U,hU,M,hM⟩ := T.vertical_bound hx h.projection hc
    refine ⟨U,hU,max 1 M,le_max_left ..,fun H hH E hE he => ?_⟩
    have h₁ : 1 ≤ H := (le_max_left ..).trans hH
    have hn : (E.card : ℝ) ≤ M := Nat.cast_le.mpr (hM E hE he.1 he.2.2)
    exact (hn.trans (le_max_right ..)).trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h₁))
  have hd' : T.d < q := by omega
  have hq : 1 < q := by omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt hd'))
  obtain ⟨V,hV,d,B,hB⟩ := sheets_cover T hx h.witness hd' m
  obtain ⟨U,hU,C,hC,hc⟩ := ih k (Nat.lt_succ_self k) d

  refine ⟨_, inter_mem hV (inter_mem hs (hx hU)), max B C,hC.trans (le_max_right ..),?_⟩
  intro H hH E hE he
  have hHC := (le_max_right B C).trans hH
  have hpos := (zero_le_one.trans hC).trans hHC
  obtain ⟨F,hsub,hcov,hn,hdep⟩ := hB H ((le_max_left ..).trans hH) E
    (fun i hi => (hE i hi).1) he.1 (he.2.1 hq)
  have hbound (A) (hA : A ∈ F) : (A.card : ℝ) ≤ C*H^(cost k) := by
    have hh := hsub A hA
    exact hc H hHC x A (fun i hi => ⟨(hE i (hh hi)).2.1.1,(hE i (hh hi)).2.2⟩)
      (fun i hi j hj => ha _ _ (he.1 _ (hh hi) _ (hh hj)))
      ⟨fun _ i hi => he.2.1 hq _ (hh hi),he.2.2.mono hh⟩ (hdep A hA)
  calc
    (E.card : ℝ) ≤ F.card * (C*H^(cost k)) := card_cover F id hcov hbound
    _ ≤ H^(4*(k+1)+4) * (C*H^(cost k)) := mul_le_mul_of_nonneg_right hn (by positivity)
    _ = C*H^(cost (k+1)) := by rw [cost, if_neg (by omega : k ≠ 0), pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

end
end ZilberPink.Coordinates.HorizontalDimension.Cuts

/-! ## Adjoining the complex parameter to the coefficients of a cut -/

namespace ZilberPink.Coordinates.HorizontalDimension.Cuts
open Set Filter Weierstrass ComplexGerms Module
open scoped Topology
noncomputable section
variable {n s j q b m k : ℕ} {S W : Set (Vec n)} {v : Vec n → Vec j}
  {w : Vec n → Vec s} {p : Vec n → Vec k}

theorem family_bound (h : FiberRank S W v w p)
    (ih : ∀ q' < q, ∀ b', FiberUniform S v w p m q' b')
    {I : Type} (L : Ultrafilter I) {a : I → Vec (size s b)} {x : I → Vec n}
    {c : Vec (size s b)} (ha : Tendsto a L (𝓝 c)) (hx : Tendsto x L (𝓝 0))
    (hs : ∀ᶠ i in (L : Filter I), x i ∈ S ∧ Good q (a i) ∧ w (x i) ∈ roots (a i)) :
    ∃ U ∈ L, PowerBound (fun H E => Single a E ∧ Single (p ∘ x) E ∧
      Eligible m q (v ∘ x) (w ∘ x) H E) (cost q) U := by
  classical
  let E := Vec (size s b) × Vec k
  let e := (finBasis ℂ E).equivFun.toContinuousLinearEquiv
  let A := Vec (finrank ℂ E)
  let t := fun i => e (a i - c, p (x i) - p 0)
  let f : A × Vec n → Vec (size s b) × Vec n := fun z => ((e.symm z.1).1, z.2)
  let g : A × Vec n → Vec k := fun z => p z.2 - (p 0 + (e.symm z.1).2)
  let R := f ⁻¹' fiber W w c ∩ {z | g z = 0}
  have ht : Tendsto t L (𝓝 0) := by
    have h₁ := ha.sub_const c
    have h₂ := (h.parameter.continuousAt.tendsto.comp hx).sub_const (p 0)
    have hu : Tendsto (fun i => (a i-c, p (x i) - p 0)) L (𝓝 (0 : E)) := by
      simpa only [sub_self,Function.comp_apply,Prod.mk_zero_zero] using h₁.prodMk_nhds h₂
    simpa only [map_zero] using (e.continuous.tendsto 0).comp hu
  have hR : ZerosAt R 0 := by
    have hz : AnalyticAt ℂ (fun z : A × Vec n => e.symm z.1) 0 :=
      (e.symm.toContinuousLinearMap.analyticAt _).comp analyticAt_fst
    have hf : AnalyticAt ℂ f 0 := (analyticAt_fst.comp hz).prod analyticAt_snd
    have hg : AnalyticAt ℂ g 0 := (h.parameter.comp_of_eq analyticAt_snd rfl).sub
      (analyticAt_const.add (analyticAt_snd.comp hz))
    apply ((fiber_equations h c).preimage hf (by simp [f])).inter
    refine ⟨Finset.univ.image (fun i z => g z i), ?_, ?_⟩
    · rintro _ h'
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp h'
      exact analyticAt_pi_iff.mp hg j
    exact .of_forall fun y => by
      simp only [Finset.forall_mem_image,Finset.mem_univ,true_implies]
      change g y = 0 ↔ ∀ i, g y i = 0
      exact funext_iff
  have he i y : (t i,y) ∈ R ↔ (y ∈ W ∧ w y ∈ roots (a i)) ∧ p y = p (x i) := by
    change ((y ∈ W ∧ w y ∈ roots (c + (e.symm (t i)).1)) ∧ p y - (p 0 + (e.symm (t i)).2) = 0) ↔ _
    rw [show e.symm (t i) = (a i - c, p (x i) - p 0) from e.symm_apply_apply _]
    simp only [add_sub_cancel, sub_eq_zero]
  obtain ⟨T⟩ := hasSheets n L t x ht hx hR
    (hs.mono fun i hi => (he i _).mpr ⟨⟨h.sub hi.1,hi.2.2⟩,rfl⟩)
  have hp i j (hh : t i = t j) : p (x i) = p (x j) :=
    sub_left_inj.mp (congrArg Prod.snd (e.injective hh))
  obtain ⟨U,hU,B,hB,h⟩ := sheet_bound h ih T hx (hs.mono fun _ hi => ⟨hi.1,hi.2.1⟩)
    (fun i y => (he i y).mp) hp
  refine ⟨U,hU,B,hB,fun H hH D hD hd => h H hH D hD ⟨?_,hd.2.2⟩⟩
  intro i hi j hj
  have h' : p (x i) = p (x j) := hd.2.1 i hi j hj
  unfold t
  rw [hd.1 i hi j hj,h']

end
end ZilberPink.Coordinates.HorizontalDimension.Cuts

/-!
## A local subpower estimate with no restriction on the matrix family

Induct on the number of algebraically independent witness coordinates.
At each step the polynomials are allowed to vary. Compactify their
coefficients, keeping the rank hypothesis only at the sample points.
-/

namespace ZilberPink.Coordinates.HorizontalDimension
open Filter Set
open scoped Topology
noncomputable section
variable {n s j q b m k : ℕ} {p : Vec n → Vec k} {S W : Set (Vec n)} {v : Vec n → Vec j} {w : Vec n → Vec s}

namespace Cuts

private def tests (S : Set (Vec n)) (w : Vec n → Vec s) (q b : ℕ) :=
  {z : Vec (size s b) × Vec n | ‖z.1‖ ≤ 1 ∧ Good q z.1 ∧ z.2 ∈ S ∧ w z.2 ∈ roots z.1}

private theorem all_fibers (h : FiberRank S W v w p)
    (ih : ∀ q' < q, ∀ b', FiberUniform S v w p m q' b') :
    ∃ U ∈ 𝓝 (0 : Vec n), PowerBound
      (fun H E => Single Prod.fst E ∧ Single (p ∘ Prod.snd) E ∧ Eligible m q (v ∘ Prod.snd) (w ∘ Prod.snd) H E)
      (cost q) (tests S w q b ∩ Prod.snd ⁻¹' U) := by
  let D := tests S w q b
  let P := fun H (E : Finset (Vec (size s b) × Vec n)) =>
    Single Prod.fst E ∧ Single (p ∘ Prod.snd) E ∧ Eligible m q (v ∘ Prod.snd) (w ∘ Prod.snd) H E
  let l := comap Prod.snd (𝓝 (0 : Vec n)) ⊓ 𝓟 D
  have hm : ∀ H E A, A ⊆ E → P H E → P H A := fun _ _ _ h h' =>
    ⟨h'.1.mono h, h'.2.1.mono h, h'.2.2.mono h⟩
  have hf (L : Ultrafilter (Vec (size s b) × Vec n)) (hl : (L : Filter _) ≤ l) :
      ∃ U ∈ L, PowerBound P (cost q) U := by
    have hz : ∀ᶠ z in (L : Filter (Vec (size s b) × Vec n)), z ∈ D :=
      le_principal_iff.mp (hl.trans inf_le_right)
    have hx : Tendsto Prod.snd (L : Filter (Vec (size s b) × Vec n)) (𝓝 (0 : Vec n)) := by
      intro U hU
      exact (hl.trans inf_le_left) (preimage_mem_comap hU)
    have he : (L.map Prod.fst : Filter (Vec (size s b))) ≤ 𝓟 (Metric.closedBall 0 1) :=
      le_principal_iff.mpr (hz.mono fun _ h => mem_closedBall_zero_iff.mpr h.1)
    obtain ⟨c,_,hc⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds (L.map Prod.fst) he
    exact family_bound h ih L (x := Prod.snd) (a := Prod.fst) hc hx
      (hz.mono fun _ ht => ⟨ht.2.2.1, ht.2.1, ht.2.2.2⟩)
  obtain ⟨V,hV,B,hB,hb⟩ := PowerBound.of_ultra hm hf
  obtain ⟨U,hU,hu⟩ := mem_comap.mp (eventually_inf_principal.mp hV)
  refine ⟨U,hU,B,hB,fun H hH E hE he => hb H hH E ?_ he⟩
  exact fun i hi => hu (hE i hi).2 (hE i hi).1

theorem fiber_count (h : FiberRank S W v w p) (m q b : ℕ) : FiberUniform S v w p m q b := by
  classical
  induction q using Nat.strong_induction_on generalizing b with
  | h q ih =>
    obtain ⟨U,hU,B,hB,hb⟩ := all_fibers (b := b) h ih
    refine ⟨U,hU,B,hB,?_⟩
    intro H hH I x E hE hp he hrel
    obtain ⟨a, ha, hg, hw⟩ := hrel.represented
    let g := fun i => (a,x i)
    have hi : InjOn g E := fun _ hx _ hy h => he.2 hx hy (congrArg (v ∘ Prod.snd) h)
    rw [← Finset.card_image_of_injOn hi]
    refine hb H hH (E.image g) ?_ ?_
    · intro y hy
      obtain ⟨i,ht,rfl⟩ := Finset.mem_image.mp hy
      exact ⟨⟨ha,hg,(hE i ht).1,hw ⟨i,ht⟩⟩,(hE i ht).2⟩
    refine ⟨?_,?_,?_,?_⟩
    · intro _ hy _ hz
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hz
      rfl
    · intro _ hy _ hz
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
      exact hp _ hi _ hj
    · intro hk _ hy
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
      exact he.1 hk i hi
    intro _ hy _ hz h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hz
    exact congrArg g (he.2 hi hj h)

theorem uniform_count (h : RankCondition S W v w) (m q b : ℕ) : Uniform S v w m q b := by
  have h' : FiberRank S W v w (fun _ => (0 : Vec 0)) :=
    ⟨h.sub, h.equations, h.projection, h.witness, analyticAt_const,
      fun hg hs hw hi _ hd hr => h.constant hg hs hw hi hd hr⟩
  obtain ⟨U,hU,B,hB,h⟩ := fiber_count h' m q b
  exact ⟨U,hU,B,hB, fun H hH _ x E he => h H hH x E he (fun _ _ _ _ => rfl)⟩

end Cuts

theorem FiberRank.count (h : FiberRank S W v w p) (m : ℕ) :
    ∃ U ∈ 𝓝 (0 : Vec n), ∃ B : ℝ, 1 ≤ B ∧ ∀ H ≥ B, ∀ {I : Type} (x : I → Vec n) (E : Finset I),
      (∀ i∈E, x i ∈ S ∩ U) → Cuts.Single (p ∘ x) E → (∀ i∈E, BoundedRatios (w (x i)) (H^m)) →
      InjOn (v ∘ x) E → (E.card : ℝ) ≤ B * H^(Cuts.cost s) := by
  obtain ⟨U,hU,B,hB,hb⟩ := Cuts.fiber_count h m s 0
  refine ⟨U,hU,B,hB,?_⟩
  intro H hH I x E hE hp he hi
  apply hb H hH x E hE hp ⟨fun _ => he,hi⟩
  intro J hJ
  exact (hJ.not_ge (by simpa using Finset.card_le_univ J)).elim

end
end ZilberPink.Coordinates.HorizontalDimension
