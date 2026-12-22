import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ZilberPink.CommonPole.Counting
import ZilberPink.CommonPole.Disks
import ZilberPink.CompactCurve
import ZilberPink.ComplexPoints
import ZilberPink.PointBounds.Disks
import ZilberPink.PointBounds.Incidence

/-!
# From local integer-power estimates to subpower counting on compact sets

The exponent C on the number of points must be independent of k.
The neighborhoods, thresholds and analytic coordinates may all depend on k.
Compactness is for the classical topology of the model.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Set Filter
open scoped Topology
noncomputable section

/-- Convert a fixed counting exponent at arbitrary input powers
to an arbitrary positive real exponent at input height H. -/
theorem subpower_of_card_bounds {X : Type} {P : X → Prop} {D : X → ℕ} {C : ℕ}
    (h : ∀ k : ℕ, ∃ B : ℝ, 1 ≤ B ∧ ∀ H ≥ B, ∀ E : Finset X,
      (∀ y ∈ E, P y ∧ (D y:ℝ) ≤ H^k) → (E.card:ℝ) ≤ B*H^C)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ H : ℝ, 1 ≤ H →
      let S := {y | P y ∧ (D y:ℝ) ≤ H}
      S.Finite ∧ (S.ncard:ℝ) ≤ A*H^ε := by
  let η := ε/((C:ℝ)+1)
  have hη : 0 < η := by unfold η;positivity
  have hc : η*(C:ℝ) ≤ ε := by
    have ht : η*((C:ℝ)+1) = ε := by unfold η;field_simp
    linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (1/η)
  have hk' : 1 ≤ η*(k:ℝ) := by rw [div_lt_iff₀ hη,mul_comm] at hk;exact hk.le
  obtain ⟨B,hB,hbound⟩ := h k
  refine ⟨B^(C+1),by positivity,?_⟩
  intro H hH S
  have h₀ : 0 ≤ H := by linarith
  let T := B*H^η
  have ht : B ≤ T := le_mul_of_one_le_right (by linarith) (Real.one_le_rpow hH hη.le)
  have hk'' : H ≤ T^k := by
    calc
      _ = H^(1:ℝ) := (Real.rpow_one _).symm
      _ ≤ H^(η*(k:ℝ)) := Real.rpow_le_rpow_of_exponent_le hH hk'
      _ ≤ _ := by
        rw [Real.rpow_mul_natCast h₀,show T^k = B^k*(H^η)^k from mul_pow ..]
        exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hB)
  have hh : B*T^C ≤ B^(C+1)*H^ε := by
    rw [show T^C = B^C*(H^η)^C from mul_pow ..,←Real.rpow_mul_natCast h₀,←mul_assoc,←pow_succ']
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hH hc) (by positivity)
  have he (E : Finset X) (hE : (E : Set X) ⊆ S) : (E.card:ℝ) ≤ B*T^C :=
    hbound T ht E (fun _ hy => ⟨(hE hy).1,(hE hy).2.trans hk''⟩)
  have hs : S.Finite := by
    by_contra hn
    obtain ⟨m,hm⟩ := exists_nat_gt (B*T^C)
    obtain ⟨E,hE,he'⟩ := Set.Infinite.exists_subset_card_eq hn m
    exact hm.not_ge (he' ▸ he E hE)
  refine ⟨hs,?_⟩
  rw [Set.ncard_eq_toFinset_card S hs]
  exact (he hs.toFinset (by simp)).trans hh

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)

/-- Arbitrary powers are allowed on the denominator, with a fixed
exponent on the number of distinct points. -/
def LocalCount (P : X → Prop) (D : X → ℕ) (C : ℕ) : Prop :=
  ∀ (k : ℕ) (x : X), ∃ U ∈ 𝓝 (M.point x), ∃ B : ℝ, ∀ H ≥ B, ∀ E : Finset X,
    (∀ y ∈ E, M.point y ∈ U ∧ P y ∧ (D y:ℝ) ≤ H^k) → (E.card:ℝ) ≤ H^C

variable {M} {P : X → Prop} {D D' : X → ℕ} {C : ℕ}

namespace LocalCount

/-- A polynomial upper bound on D in terms of D' permits counting by D'. -/
theorem polynomial (h : M.LocalCount P D C) (a : ℝ) (m : ℕ)
    (ha : ∀ x, P x → (D x:ℝ) ≤ a*(1+(D' x:ℝ))^m) : M.LocalCount P D' C := by
  intro k x
  obtain ⟨U,hU,B,hB⟩ := h ((k+1)*m+1) x
  refine ⟨U,hU,max B (max 2 a),?_⟩
  intro H hH E hE
  simp only [max_le_iff] at hH
  have h₁ : 1 ≤ H := by linarith [hH.2.1]
  refine hB H hH.1 E fun y hy => ?_
  obtain ⟨hu,hp,hd⟩ := hE y hy
  refine ⟨hu,hp,(ha y hp).trans ?_⟩
  have hk : 1+(D' y:ℝ) ≤ H^(k+1) := by
    rw [pow_succ]
    linarith [one_le_pow₀ (n:=k) h₁,mul_le_mul_of_nonneg_left hH.2.1 (by positivity : 0 ≤ H^k)]
  rw [pow_succ',pow_mul]
  exact mul_le_mul hH.2.2 (pow_le_pow_left₀ (by positivity) hk _) (by positivity) (by linarith)

private theorem cover (h : M.LocalCount P D C) (K : Set M.Points) (hK : IsCompact K) (k : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ H ≥ B, ∀ E : Finset X,
      (∀ y ∈ E, M.point y ∈ K ∧ P y ∧ (D y:ℝ) ≤ H^k) → (E.card:ℝ) ≤ B*H^C := by
  classical
  choose U hU B hB using fun z : M.Points => h k (M.value z)
  obtain ⟨F,_,hF⟩ := hK.elim_nhds_subcover U (fun z _ => hU z)
  obtain ⟨R,hR⟩ := (F.image B).finite_toSet.bddAbove
  refine ⟨max 1 (max R F.card),le_max_left ..,?_⟩
  intro H hH E hE
  have h₁ := (le_max_left ..).trans hH
  let T z := E.filter (fun x => M.point x ∈ U z)
  have ht (z) (hz : z ∈ F) : ((T z).card:ℝ) ≤ H^C := by
    refine hB z H ((hR (Finset.mem_image_of_mem B hz)).trans ((le_max_left ..).trans
      ((le_max_right ..).trans hH))) _ ?_
    intro y hy
    obtain ⟨hy,hu⟩ := Finset.mem_filter.mp hy
    exact ⟨hu,(hE y hy).2⟩
  have he : E ⊆ F.biUnion T := by
    intro y hy
    obtain ⟨z,hz,hu⟩ := mem_iUnion₂.mp (hF (hE y hy).1)
    exact Finset.mem_biUnion.mpr ⟨z,hz,Finset.mem_filter.mpr ⟨hy,hu⟩⟩
  calc
    _ ≤ ∑ z ∈ F, ((T z).card:ℝ) := by
      exact_mod_cast (Finset.card_le_card he).trans Finset.card_biUnion_le
    _ ≤ F.card*H^C := by simpa using Finset.sum_le_sum ht
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) (by positivity)

/-- Finiteness is part of the conclusion. A cardinality bound alone
would not exclude infinite sets, whose natural-number cardinal is zero. -/
theorem subpower (h : M.LocalCount P D C) (K : Set M.Points) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ H : ℝ, 1 ≤ H →
      let S := {y | M.point y ∈ K ∧ P y ∧ (D y:ℝ) ≤ H}
      S.Finite ∧ (S.ncard:ℝ) ≤ A*H^ε := by
  let Q : X → Prop := fun y => M.point y ∈ K ∧ P y
  have hb (k : ℕ) : ∃ B : ℝ, 1 ≤ B ∧ ∀ H ≥ B, ∀ E : Finset X,
      (∀ y ∈ E, Q y ∧ (D y:ℝ) ≤ H^k) → (E.card:ℝ) ≤ B*H^C := by
    obtain ⟨B,h₁,h₂⟩ := h.cover K hK k
    exact ⟨B,h₁,fun H hH E he => h₂ H hH E (fun y hy =>
      ⟨(he y hy).1.1,(he y hy).1.2,(he y hy).2⟩)⟩
  simpa only [Q,and_assoc] using subpower_of_card_bounds hb ε hε

end LocalCount
end
end ZilberPink.Coordinates.ProjectiveModel

/-!
# Counting integer witnesses on a disk

Order the subsets of the witness coordinates by decreasing
size. Each elimination costs a factor of at most the
fifteenth power of the scale. The loss is independent of
the exponent allowed in the height bound. No separation
of the points on the disk is assumed.
-/

namespace ZilberPink.IncidenceCount

open Set Filter Metric
open scoped Topology
noncomputable section
variable {p h : ℕ} (F : Family h (p+2) p)

private theorem dense_step (b k : ℕ) (J : Finset (Fin h)) :
    ∃ L, ∀ (x : ℂ → Fin (p+2) → ℂ) (M : ℕ) (C : ℝ), Chart x L 0 3 M C →
      ∃ B : ℝ, ∀ H ≥ B, ∀ (I : Type) (E : Finset I) (z : I → ℂ) (w : I → Fin h → ℤ),
      H^15 ≤ (E.card:ℝ) → InjOn z E → (∀ i ∈ E, ‖z i‖ ≤ 1) →
      (∀ i ∈ E, ∀ j, ‖(w i j:ℂ)‖ ≤ H^k) →
      (∀ i ∈ E, Fin.append (fun j => (w i j:ℂ)) (x (z i)) ∈ F.locus) →
      (∀ K : Finset (Fin h), J.card < K.card → Dependent (sample w E) b K) →
      ∃ G ⊆ E, (E.card:ℝ) ≤ H^15*G.card ∧ Dependent (sample w G) (h*L) J := by
  classical
  obtain ⟨L,T,ht,hr⟩ := F.relations b k J
  let U := Column J L
  let m := Fintype.card U
  have hm : 0 < m := Fintype.card_pos
  have hT : T < m := by
    change 2*(T*(4*(k*(h*L))+1)) ≤ m at ht
    have : T ≤ T*(4*(k*(h*L))+1) := Nat.le_mul_of_pos_right T (by omega)
    omega
  refine ⟨L,fun x M C hc => ?_⟩
  obtain ⟨B,hB⟩ := hc.dense_advance (U:=U) (k*(h*L)) T (2^m*(m*M)) ht
  refine ⟨max 1 B,fun H hH I E z w hs hi hz hw hf hd => ?_⟩
  let Y : U → I → ℤ := values w
  have hy (j : U) (i : I) (he : i ∈ E) : ‖(Y j i:ℂ)‖ ≤ H^(k*(h*L)) := by
    rw [pow_mul]
    exact values_bound (fun i : E => w i.val) (one_le_pow₀ ((le_max_left ..).trans hH))
      (fun i => hw i.val i.property) j ⟨i,he⟩
  have hu := hr E (fun i => w i.val) (fun i => x (z i.val)) (fun i => hf i.val i.property) hd
  obtain ⟨c,⟨j,hj⟩,he⟩ := hu U id hT
  have hel := hc.eliminate_of_relations (fun i : E => z i.val) (fun j (i : E) => (Y j i.val:ℂ)) T
    (fun s hs => hu s Subtype.val (by rwa [Fintype.card_coe]))
  obtain ⟨G,hG,hh,hg⟩ := hB H ((le_max_right ..).trans hH) I E z Y hs hi hz hy
    ⟨c,fun h => hj (congrFun h j),fun i hi => he ⟨i,hi⟩⟩ hel
  exact ⟨G,hG,hh,dependent_of_values (fun i : G => w i.val) hg⟩

private theorem dense_induction (k : ℕ) (A : Finset (Finset (Fin h))) (b : ℕ) :
    ∃ Λ : Finset ℕ, ∀ (x : ℂ → Fin (p+2) → ℂ) (M : ℕ) (C : ℝ), (∀ L ∈ Λ, Chart x L 0 3 M C) →
      ∃ B : ℝ, ∀ H ≥ B, ∀ (I : Type) (E : Finset I) (z : I → ℂ) (w : I → Fin h → ℤ),
      InjOn z E → (∀ i ∈ E, ‖z i‖ ≤ 1) →
      (∀ i ∈ E, ∀ j, ‖(w i j:ℂ)‖ ≤ H^k) →
      (∀ i ∈ E, Fin.append (fun j => (w i j:ℂ)) (x (z i)) ∈ F.locus) →
      (∀ J, J ∉ A → Dependent (sample w E) b J) → (E.card:ℝ) ≤ H^(15*A.card) := by
  classical
  induction A using Finset.strongInduction generalizing b with
  | H A ih =>
    rcases A.eq_empty_or_nonempty with he|he
    · refine ⟨∅,fun _ _ _ _ => ⟨1,fun H hH I E z w _ _ _ _ hd => ?_⟩⟩
      obtain ⟨P,hP,_,ha,hv⟩ := hd ∅ (by simp [he])
      rcases E.eq_empty_or_nonempty with rfl|⟨i,hi⟩
      · simp [he]
      have hp := MvPolynomial.vars_eq_empty_iff_eq_C.mp (Finset.subset_empty.mp ha)
      have hu := hv ⟨i,hi⟩
      rw [hp,MvPolynomial.eval_C] at hu
      exact (hP (hp.trans (by rw [hu,map_zero]))).elim
    obtain ⟨J,hJ,hmax⟩ := A.exists_max_image (fun J => J.card) he
    obtain ⟨L,hL⟩ := dense_step F b k J
    obtain ⟨Λ,hΛ⟩ := ih (A.erase J) (Finset.erase_ssubset hJ) (max b (h*L))
    refine ⟨insert L Λ,fun x M C hc => ?_⟩
    obtain ⟨B,hB⟩ := hL x M C (hc L (Finset.mem_insert_self ..))
    obtain ⟨D,hD⟩ := hΛ x M C (fun l hl => hc l (Finset.mem_insert_of_mem hl))
    refine ⟨max 1 (max B D),fun H hH I E z w hi hz hw hf hd => ?_⟩
    simp only [max_le_iff] at hH
    have hn := Finset.card_erase_add_one hJ
    rcases le_total (E.card:ℝ) (H^15) with hs|hs
    · exact hs.trans (pow_le_pow_right₀ hH.1 (by omega))
    obtain ⟨G,hG,hg,hrel⟩ := hB H hH.2.1 I E z w hs hi hz hw hf
      (fun K hK => hd K (fun ht => hK.not_ge (hmax K ht)))
    have hh : (G.card:ℝ) ≤ H^(15*(A.erase J).card) := by
      apply hD H hH.2.2 I G z w (hi.mono hG) (fun i h => hz i (hG h))
        (fun i h => hw i (hG h)) (fun i h => hf i (hG h))
      intro K hK
      by_cases he : K = J
      · subst K
        exact hrel.restrict (by rfl) (le_max_right ..)
      exact (hd K (fun ht => hK (Finset.mem_erase.mpr ⟨he,ht⟩))).restrict hG (le_max_left ..)
    rw [show 15*A.card = 15 + 15*(A.erase J).card by omega,pow_add]
    exact hg.trans (mul_le_mul_of_nonneg_left hh (pow_nonneg (zero_le_one.trans hH.1) _))

/-- The exponent on the right depends only on the number h of
integer coordinates. In particular it stays fixed as k grows. -/
theorem Family.local_count (k : ℕ) (x : ℂ → Fin (p+2) → ℂ) (hx : AnalyticAt ℂ x 0)
    (hf : ∀ P : MvPolynomial (Fin (p+2)) ℂ,
      (∀ᶠ t in 𝓝 0, MvPolynomial.eval (x t) P = 0) → P = 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ B : ℝ, ∀ H ≥ B, ∀ (I : Type) (E : Finset I) (z : I → ℂ) (w : I → Fin h → ℤ),
      InjOn z E → (∀ i ∈ E, ‖z i‖ ≤ r) →
      (∀ i ∈ E, ∀ j, ‖(w i j:ℂ)‖ ≤ H^k) →
      (∀ i ∈ E, Fin.append (fun j => (w i j:ℂ)) (x (z i)) ∈ F.locus) →
      (E.card:ℝ) ≤ H^(15*2^h) := by
  classical
  obtain ⟨Λ,hΛ⟩ := dense_induction F k Finset.univ 0
  obtain ⟨δ,hd,M,C,hc⟩ := chart_list (Λ:=Λ) (fun L _ => chart_at (analyticAt_pi_iff.mp hx) (forms_independent hf))
  let r := δ/3
  have hr : 0 < r := div_pos hd (by norm_num)
  have hr' : (r:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  obtain ⟨B,hB⟩ := hΛ _ M C (fun L hL => (hc L hL).scale hr (by dsimp [r];linarith))
  refine ⟨r,hr,B,fun H hH I E z w hi hz hw hm => ?_⟩
  let g i := z i / (r:ℂ)
  have hg (i : I) : (r:ℂ)*g i = z i := mul_div_cancel₀ _ hr'
  have hu : InjOn g E := fun i he j he' ha =>
    hi he he' ((hg i).symm.trans ((congrArg (fun z => (r:ℂ)*z) ha).trans (hg j)))
  have hn (i : I) (he : i ∈ E) : ‖g i‖ ≤ 1 := by
    rw [show ‖g i‖ = ‖z i‖ / r by simp [g,abs_of_pos hr],div_le_one hr]
    exact hz i he
  have hh := hB H hH I E g w hu hn hw (fun i he => by simpa only [zero_add,hg] using hm i he)
    (fun _ h => (h (Finset.mem_univ _)).elim)
  simpa using hh

end
end ZilberPink.IncidenceCount

/-!
# Counting on a local plot of a curve

Transfer the disk count to an actual neighborhood in the
complex point topology. It suffices to choose a single
preimage of each point.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open IncidenceCount Set Filter
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n p h : ℕ} {M : ProjectiveModel X n} {x : X}
    {T : X → Prop} {D : X → ℕ}

theorem LocalPlot.count_incidence (P : M.LocalPlot univ x 1) (F : Family h (p+2) p)
    (f : Vec 1 → Vec (p+2)) (hf : AnalyticAt ℂ f 0)
    (hi : ∀ q : MvPolynomial (Fin (p+2)) ℂ, (∀ᶠ t in 𝓝 0, MvPolynomial.eval (f t) q = 0) → q = 0)
    (C : ℕ) (hw : ∀ᶠ t in 𝓝 0, T (P.g t) → ∃ w : Fin h → ℤ,
      (∀ j, ‖(w j:ℂ)‖ ≤ (C*D (P.g t):ℕ)) ∧ Fin.append (fun j => (w j:ℂ)) (f t) ∈ F.locus)
    (k : ℕ) : ∃ U ∈ 𝓝 (M.point x), ∃ B : ℝ, ∀ H ≥ B, ∀ E : Finset X,
      (∀ y ∈ E, M.point y ∈ U ∧ T y ∧ (D y:ℝ) ≤ H^k) → (E.card:ℝ) ≤ H^(15*2^h) := by
  classical
  let g : ℂ → Vec 1 := fun z _ => z
  have he (t : Vec 1) : g (t 0) = t := funext fun i => congrArg t (Subsingleton.elim 0 i)
  have hg : AnalyticAt ℂ g 0 := analyticAt_pi_iff.mpr fun _ => analyticAt_id
  have hp : Tendsto (fun t : Vec 1 => t 0) (𝓝 0) (𝓝 0) := (continuous_apply 0).continuousAt
  have hj (q : MvPolynomial (Fin (p+2)) ℂ) (hq : ∀ᶠ t in 𝓝 0, MvPolynomial.eval (f (g t)) q = 0) : q = 0 := by
    apply hi q
    filter_upwards [hp.eventually hq] with t ht
    rwa [he] at ht
  obtain ⟨r,hr,L,hL⟩ := F.local_count (k+1) (f ∘ g) (hf.comp_of_eq hg rfl) hj
  let A (y : X) := T y → ∃ u : ℂ, ∃ w : Fin h → ℤ, P.g (g u) = y ∧ ‖u‖ ≤ r ∧
    (∀ j, ‖(w j:ℂ)‖ ≤ (C*D y:ℕ)) ∧ Fin.append (fun j => (w j:ℂ)) (f (g u)) ∈ F.locus
  have hn : M.Near x A := by
    apply P.near_of_eventually
    filter_upwards [hp.eventually (Metric.ball_mem_nhds 0 hr),hw] with t ht hh ht'
    obtain ⟨w,hw,hf⟩ := hh ht'
    exact ⟨t 0,w,by rw [he],(mem_ball_zero_iff.mp ht).le,hw,by rwa [he]⟩
  refine ⟨{u | A (M.value u)},(M.eventually_point_iff x _).mpr hn,max L C,?_⟩
  intro H hH E hE
  have ha (i : E) := (hE i.val i.property).1 (hE i.val i.property).2.1
  choose u w hu hz hb hm using ha
  have hu' : Function.Injective u := by
    intro i j h
    apply Subtype.ext
    exact (hu i).symm.trans ((congrArg (P.g ∘ g) h).trans (hu j))
  have hb' (i : E) (j) : ‖(w i j:ℂ)‖ ≤ H^(k+1) := by
    have hc := (le_max_right L (C:ℝ)).trans hH
    calc
      _ ≤ (C:ℝ)*D i.val := by simpa only [Nat.cast_mul] using hb i j
      _ ≤ H*H^k := mul_le_mul hc (hE i.val i.property).2.2 (by positivity) ((Nat.cast_nonneg _).trans hc)
      _ = _ := (pow_succ' ..).symm
  have hh := hL H ((le_max_left ..).trans hH) E Finset.univ u w hu'.injOn (fun i _ => hz i)
    (fun i _ => hb' i) (fun i _ => hm i)
  simpa only [Finset.card_univ,Fintype.card_coe] using hh

end
end ZilberPink.Coordinates.ProjectiveModel
