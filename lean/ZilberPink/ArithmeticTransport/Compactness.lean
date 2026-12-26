import ZilberPink.ArithmeticTransport.Discriminants
import ZilberPink.ArithmeticTransport.Separators
import ZilberPink.RiemannArithmeticLoops
import ZilberPink.RiemannMomentConjugacy

/-!
# Sequential compactness of moment presentations

Represent a sequence of labeled covers of a given degree with the same
numbers of variables and coefficients. A subsequence limits to valid
covering data with pairwise distinct labels.
-/

/-!
## Uniform bounds for the moment presentations

Uniform growth of the sheet coordinates bounds the degree and coefficients
of each symmetric moment. The same array size works for the entire sequence
-/

namespace ZilberPink.RiemannCover.Moments
open PathCover Filter Function Polynomial
open scoped Topology
noncomputable section

variable {P : ℕ → Finset ℂ} {d n N : ℕ} {C : ℝ}
    (v : ∀ k, punctured (P k) → Rows d n ℂ)
    (hg : ∀ k t i j, ‖v k t i j‖ ≤ C * (1+‖t.val‖)^N)
    (p : ℕ → Entry n → Poly)
    (hp : ∀ k b (t : punctured (P k)), (p k b).map (evalRingHom t.val) = table (v k t) b)

include hg hp

private theorem column_bound (b : Entry n) (i : ℕ) :
    ∃ (m : ℕ) (B : ℝ), ∀ k, ((p k b).coeff i).natDegree ≤ m ∧
      ∀ j, ‖((p k b).coeff i).coeff j‖ ≤ B := by
  let Y := Σ k, punctured (P k)
  let z (u : Y) := u.2.val
  let w (u : Y) := uncurry (v u.1 u.2)
  have h (j) : Grows z (fun u => w u j) := Grows.of_bound (fun x => hg x.1 x.2 j.1 j.2)
  obtain ⟨D, m, _, hm⟩ := Grows.polynomial h ((generic d b).coeff i)
  refine ⟨m, D*2^m, fun k => growth_coeff (P := P k) fun t ht => ?_⟩
  let u : punctured (P k) := ⟨t, ht⟩
  have he : ((p k b).coeff i).eval t = MvPolynomial.eval (uncurry (v k u)) ((generic d b).coeff i) := by
    change (evalRingHom u.val) _ = _
    rw [←coeff_map, hp,←insert_values, coeff_map]
  rw [he]
  exact hm ⟨k, u⟩

theorem uniform_encoding (hs : ∀ k t, ∃ i, Injective (fun j => v k t j i)) :
    ∃ (m : ℕ) (a : ∀ k, Base d n m (P k)) (B : ℝ),
      (∀ k t, Presents (a k).val t.val (v k t)) ∧ (∀ k i, ‖(a k).val i‖ ≤ B) := by
  classical
  let D := (Finset.univ.sup (fun b : Entry n => (generic d b).natDegree)) + 1
  have hd k t b : (table (v k t) b).natDegree < D := by
    rw [←insert_values]
    exact natDegree_map_le.trans_lt (Nat.lt_succ_of_le (Finset.le_sup (f := fun b => (generic d b).natDegree) (Finset.mem_univ b)))
  choose H B hb using fun u : Entry n × Fin D => column_bound v hg p hp u.1 u.2.val
  let m := D + Finset.univ.sup H + 1
  have hD : D ≤ m := by dsimp only [m]; omega
  let A k (u : Key n m) := if u.2.1.val < D then ((p k u.1).coeff u.2.1.val).coeff u.2.2.val else 0
  let a k : Param n m := A k ∘ (index n m).symm
  have he k (t : punctured (P k)) : Presents (a k) t.val (v k t) := by
    refine ⟨hs k t, fun b w => ?_⟩
    rw [←eval_table, eval_eq_sum_range' ((hd k t b).trans_le hD),←Fin.sum_univ_eq_sum_range]
    unfold value
    refine Finset.sum_congr rfl fun i _ => congrArg (· * w^i.val) ?_
    simp only [a, Function.comp_apply, Equiv.symm_apply_apply, A]
    by_cases hi : i.val < D
    · let u : Entry n × Fin D := (b,⟨i.val, hi⟩)
      have hm : ((p k b).coeff i.val).natDegree < m :=
        ((hb u k).1.trans (Finset.le_sup (Finset.mem_univ u))).trans_lt (by dsimp only [m]; omega)
      rw [←hp, coeff_map]
      change _ = ((p k b).coeff i.val).eval t.val
      rw [eval_eq_sum_range' hm,←Fin.sum_univ_eq_sum_range]
      simp only [if_pos hi]
    rw [coeff_eq_zero_of_natDegree_lt ((hd k t b).trans_le (Nat.le_of_not_gt hi))]
    simp only [if_neg hi, zero_mul, Finset.sum_const_zero]
  obtain ⟨R, hR⟩ := (Set.finite_range B).bddAbove
  refine ⟨m, fun k => ⟨a k, fun t ht => ⟨_, he k ⟨t, ht⟩⟩⟩, max 0 R, he, fun k i => ?_⟩
  let u := (index n m).symm i
  change ‖A k u‖ ≤ _
  unfold A
  split
  · rename_i h
    let b : Entry n × Fin D := (u.1,⟨u.2.1.val, h⟩)
    exact ((hb b k).2 _).trans ((hR ⟨b, rfl⟩).trans (le_max_right ..))
  rw [norm_zero]
  exact le_max_left ..

end
end ZilberPink.RiemannCover.Moments

/-!
## Moment equations with prescribed labels at the mark
-/

namespace ZilberPink.RiemannCover.Moments
open Set Function Filter PathCover
open scoped Topology
noncomputable section

variable {P : Finset ℂ} {Ω : Type} [TopologicalSpace Ω] [T2Space Ω]
    {π : Ω → punctured P} (S : Sheets π) {d n m : ℕ}
    (F : S.CoordinatesOn n) (e : Fin d ≃ S.I)

def rows (t : punctured P) : Rows d n ℂ := F.v ∘ S.list t ∘ e

theorem row_moments (b : Entry n) :
    ∃ p : Poly, ∀ t, p.map (Polynomial.evalRingHom t.val) = table (rows S F e t) b := by
  have hd : d = S.degree := by simpa only [Sheets.I, Fintype.card_fin] using Fintype.card_congr e
  subst d
  obtain ⟨p, hp⟩ := exists_moment S F.controlled b
  refine ⟨p, fun t => (hp t).trans ?_⟩
  exact (form_perm (convertRows Polynomial.C (F.v ∘ S.list t)) b Polynomial.X e).symm

omit [T2Space Ω] in
theorem range_of_rows (a : Base d n m P)
    (h : ∀ t, Presents a.val t.val (rows S F e t)) : range F.pos = locus a := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    obtain ⟨i, hi⟩ := S.list_surj (rfl : π x = π x)
    refine ⟨(π x).property,((h (π x)).satisfies_iff _).mpr ⟨e.symm i, ?_⟩⟩
    change F.v (S.list (π x) (e (e.symm i))) = F.v x
    rw [e.apply_symm_apply, hi]
  rintro ⟨ht, hv⟩
  let t : punctured P := ⟨v 0, ht⟩
  obtain ⟨i, hi⟩ := ((h t).satisfies_iff _).mp hv
  refine ⟨S.list t (e i), ?_⟩
  change Fin.cons (π (S.list t (e i))).val (rows S F e t i) = v
  rw [S.list_proj, hi]
  exact Fin.cons_self_tail v

def sheetNumbers (w : punctured P) : S.I ≃ ↥(π ⁻¹' {w}) :=
  (S.enumerate w).trans (Equiv.subtypeEquivRight fun x => S.mem_fiber w x)

omit [T2Space Ω] in
theorem labeled_rows (w : punctured P) (L : Fin d ≃ ↥(π ⁻¹' {w})) :
    rows S F (L.trans (sheetNumbers S w).symm) w = fun i => F.v (L i).val := by
  funext i
  exact congrArg (fun x => F.v x.val) ((sheetNumbers S w).apply_symm_apply (L i))

end
end ZilberPink.RiemannCover.Moments

/-!
## Limits of the fiber equations

Once some tuple of distinct rows presents the limiting fiber, any
other tuple with the same tables also presents it. Thus the marking
may move while the discriminants are tested at fixed points
-/

namespace ZilberPink.RiemannCover.Moments
open Set Function Filter
open scoped Topology
noncomputable section

variable {d n m : ℕ}

theorem rows_subseq (u : ℕ → Rows d n ℂ) {C : ℝ} (h : ∀ k i j, ‖u k i j‖ ≤ C) :
    ∃ (v : Rows d n ℂ) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (u ∘ φ) atTop (𝓝 v) := by
  obtain ⟨v, φ, hφ, hv⟩ := bounded_subseq (fun k => uncurry (u k)) (fun k ij => h k ij.1 ij.2)
  exact ⟨curry v, φ, hφ, tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
    tendsto_pi_nhds.mp hv (i, j)⟩

private theorem continuous_form (b : Entry n) (w : ℂ) :
    Continuous (fun v : Rows d n ℂ => form v b w) := by
  have h (k i) : Continuous (fun v : Rows d n ℂ => skip v k w i) := by
    refine continuous_finsetProd _ fun j _ => ?_
    split <;> fun_prop
  rcases b with ⟨k, _|(_|j)⟩ <;> unfold form
  · fun_prop
  · exact continuous_finsetSum _ fun i _ => h k i
  refine continuous_finsetSum _ fun i _ => Continuous.mul ?_ (h k i)
  fun_prop

private theorem limit_values {a : ℕ → Param n m} {u : Param n m} {t : ℕ → ℂ} {z : ℂ}
    (ha : Tendsto a atTop (𝓝 u)) (ht : Tendsto t atTop (𝓝 z)) (b : Entry n) (w : ℂ) :
    Tendsto (fun k => value (a k) b (t k) w) atTop (𝓝 (value u b z w)) := by
  unfold value
  refine tendsto_finsetSum _ fun i _ => Tendsto.mul_const _ ?_
  refine tendsto_finsetSum _ fun j _ => ?_
  exact (tendsto_pi_nhds.mp ha (index n m (b, i, j))).mul (ht.pow j.val)

theorem limit_equations {a : ℕ → Param n m} {u : Param n m} {t : ℕ → ℂ} {z : ℂ}
    {v : ℕ → Rows d n ℂ} {r : Rows d n ℂ}
    (ha : Tendsto a atTop (𝓝 u)) (ht : Tendsto t atTop (𝓝 z)) (hv : Tendsto v atTop (𝓝 r))
    (he : ∀ᶠ k in atTop, Presents (a k) (t k) (v k)) :
    ∀ b w, value u b z w = form r b w := by
  intro b w
  have hl := limit_values ha ht b w
  have hr : Tendsto (fun k => form (v k) b w) atTop (𝓝 (form r b w)) :=
    ((continuous_form (d := d) b w).tendsto r).comp hv
  have he' : (fun k => value (a k) b (t k) w) =ᶠ[atTop] (fun k => form (v k) b w) :=
    he.mono fun k hk => hk.2 b w
  exact tendsto_nhds_unique (hl.congr' he') hr

theorem Presents.of_equations {v r : Rows d n ℂ} {u : Param n m} {z : ℂ}
    (h : Presents u z v) (hr : ∀ b w, value u b z w = form r b w) : Presents u z r := by
  obtain ⟨k, hk⟩ := h.1
  have he (i : Fin d) : ∃ j, v i k = r j k := by
    have ht := (h.root k _).mpr ⟨i, rfl⟩
    simpa only [hr, form, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero] using ht
  choose f hf using he
  have hi : Injective f := fun i j e => hk ((hf i).trans ((congrArg (fun x => r x k) e).trans (hf j).symm))
  have hs := Finite.surjective_of_injective hi
  refine ⟨⟨k, fun i j e => ?_⟩, hr⟩
  obtain ⟨a, rfl⟩ := hs i
  obtain ⟨b, rfl⟩ := hs j
  exact congrArg f (hk ((hf a).trans (e.trans (hf b).symm)))

end
end ZilberPink.RiemannCover.Moments

/-!
## Nondegeneration away from the limiting poles

At each fixed point a discriminant bound gives a distinct limiting
fiber. These pointwise extractions may depend on the point. The
coefficients and the labels above the moving mark converge on one
common subsequence
-/

namespace ZilberPink.RiemannCover.Moments
open Set Function Filter PathCover
open scoped Topology
noncomputable section

variable {P : ℕ → Finset ℂ} {P₀ : Finset ℂ} {d n m N : ℕ} {C B : ℝ}
    (v : ∀ k, punctured (P k) → Rows d n ℂ) (a : ∀ k, Base d n m (P k))
    (hg : ∀ k t i j, ‖v k t i j‖ ≤ C * (1+‖t.val‖)^N)
    (he : ∀ k t, Presents (a k).val t.val (v k t))
    (hs : ∀ z ∉ P₀, ∃ i δ, 0 < δ ∧ ∀ᶠ k in atTop, ∃ t : punctured (P k),
      t.val = z ∧ δ ≤ ‖Sheets.discr (fun j => v k t j i)‖)

include hg he hs

theorem limit_good {φ : ℕ → ℕ} (hφ : StrictMono φ) {u : Param n m}
    (ha : Tendsto (fun k => (a (φ k)).val) atTop (𝓝 u)) : u ∈ Good d P₀ := by
  classical
  intro z hz
  obtain ⟨i, δ, hδ, ht⟩ := hs z hz
  let w k := if h : z ∉ P (φ k) then v (φ k) ⟨z, h⟩ else 0
  have hb k j l : ‖w k j l‖ ≤ max 0 (C * (1+‖z‖)^N) := by
    unfold w
    split
    · exact (hg _ _ _ _).trans (le_max_right ..)
    simp
  obtain ⟨r, ψ, hψ, hr⟩ := rows_subseq w hb
  have hw : ∀ᶠ k in atTop, Presents (a (φ (ψ k))).val z (w (ψ k)) ∧
      δ ≤ ‖Sheets.discr (fun j => w (ψ k) j i)‖ := by
    filter_upwards [(hφ.comp hψ).tendsto_atTop.eventually ht] with k hk
    obtain ⟨t, ht, hl⟩ := hk
    have hy : w (ψ k) = v (φ (ψ k)) t := by
      have hu : z ∉ P (φ (ψ k)) := ht ▸ t.property
      simp only [w, dif_pos hu]
      exact congrArg (v _) (Subtype.ext ht.symm)
    rw [hy,←ht]
    exact ⟨he _ _, hl⟩
  have hc : Continuous (fun s : Rows d n ℂ => ‖Sheets.discr (fun j => s j i)‖) :=
    (Sheets.discr_continuous.comp (by fun_prop)).norm
  have hl := ge_of_tendsto ((hc.tendsto r).comp hr) (hw.mono fun _ h => h.2)
  refine ⟨r,⟨i,(Sheets.discr_ne _).mp (norm_pos_iff.mp (hδ.trans_le hl))⟩, ?_⟩
  exact limit_equations (ha.comp hψ.tendsto_atTop) tendsto_const_nhds hr (hw.mono fun _ h => h.1)

theorem limit_marked (w : ∀ k, punctured (P k)) (z : punctured P₀)
    (hw : Tendsto (fun k => (w k).val) atTop (𝓝 z.val)) (hb : ∀ k i, ‖(a k).val i‖ ≤ B) :
    ∃ (φ : ℕ → ℕ) (u : Base d n m P₀) (r : Rows d n ℂ), StrictMono φ ∧
      Tendsto (fun k => (a (φ k)).val) atTop (𝓝 u.val) ∧
      Tendsto (fun k => v (φ k) (w (φ k))) atTop (𝓝 r) ∧ Presents u.val z.val r := by
  obtain ⟨u, φ, hφ, hu⟩ := bounded_subseq (fun k => (a k).val) hb
  have hgood := limit_good v a hg he hs hφ hu
  have hc : Tendsto (fun k => C*(1+‖(w k).val‖)^N) atTop (𝓝 (C*(1+‖z.val‖)^N)) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.add hw.norm).pow N)
  obtain ⟨D, hD⟩ := hc.bddAbove_range
  obtain ⟨r, ψ, hψ, hr⟩ := rows_subseq (fun k => v (φ k) (w (φ k)))
    (fun k i j => (hg _ _ i j).trans (hD ⟨_, rfl⟩))
  have hh := hu.comp hψ.tendsto_atTop
  refine ⟨φ ∘ ψ,⟨u, hgood⟩, r, hφ.comp hψ, hh, hr, ?_⟩
  obtain ⟨s, h⟩ := hgood _ z.property
  exact h.of_equations (limit_equations hh (hw.comp (hφ.comp hψ).tendsto_atTop) hr
    (Eventually.of_forall fun k => he _ _))

end
end ZilberPink.RiemannCover.Moments

/-!
## Sequential compactness of marked covering presentations

The ambient coordinates of the input covers may have unbounded dimension.
After a change of presentation, both the equations and the labeled rows
converge. All fibers away from the limiting punctures retain their degree
-/

namespace ZilberPink.Energy.Characters.Family
open Set Function Filter PathCover RiemannCover Coordinates Moments
open scoped Topology
noncomputable section

variable {B : Type} [TopologicalSpace B] {q : ℕ} (D : Family B q)
    {o : ℕ → B} {z : B} {dims : ℕ → ℕ} {d : ℕ}

theorem compact_presentations (ho : Tendsto o atTop (𝓝 z))
    (M : ∀ k, RiemannCover.Model (D.X (o k)).P (dims k))
    (L : ∀ k, Fin d ≃ (M k).layer (D.X (o k)).w) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∃ (n m : ℕ) (a : ∀ k, Moments.Base d n m (D.X (o (φ k))).P)
        (F : ∀ k, (M (φ k)).S.CoordinatesOn n)
        (u : Moments.Base d n m (D.X z).P) (U : Fin d → Vec n),
        (∀ k, range (F k).pos = Moments.locus (a k)) ∧
        Tendsto (fun k => (a k).val) atTop (𝓝 u.val) ∧
        Tendsto (fun k i => (F k).v (L (φ k) i).val) atTop (𝓝 U) ∧
        Injective U ∧ ∀ i, Moments.Satisfies u.val (D.X z).w.val (U i) := by
  let S k := (M k).S
  let w k := (D.X (o k)).w
  let e k := (L k).trans (sheetNumbers (S k) (w k)).symm
  have hd k : (S k).degree ≤ d := by
    simpa only [Sheets.I, Fintype.card_fin] using (Fintype.card_congr (e k)).ge
  obtain ⟨hq,⟨R, hR⟩, hp⟩ := D.pole_limits ho
  obtain ⟨φ, n, C, F, hφ, _, hg, hi, hs⟩ := Sheets.separating_tuple S hd hq hR hp
  let v k := rows (S (φ k)) (F (φ k)) (e (φ k))
  have hb k t i j : ‖v k t i j‖ ≤ C*(1+‖t.val‖)^(2+q*2) := by
    simpa only [v, rows, comp_apply, Sheets.list_proj] using hg (φ k) j ((S (φ k)).list t (e (φ k) i))
  have hj k t : ∃ i, Injective (fun j => v k t j i) := by
    obtain ⟨i, h⟩ := hi (φ k) t
    exact ⟨i, h.comp (e (φ k)).injective⟩
  choose p he using fun k b => row_moments (S (φ k)) (F (φ k)) (e (φ k)) b
  obtain ⟨m, a, K, ha, hK⟩ := uniform_encoding v hb p he hj
  have ht (t : ℂ) (h : t ∉ (D.X z).P) : ∃ i δ, 0 < δ ∧ ∀ᶠ k in atTop,
      ∃ s : punctured (D.X (o (φ k))).P, s.val = t ∧ δ ≤ ‖Sheets.discr (fun j => v k s j i)‖ := by
    obtain ⟨i, δ, hδ, hh⟩ := hs t h
    refine ⟨i, δ, hδ, hh.mono ?_⟩
    rintro k ⟨s, hst, hb⟩
    refine ⟨s, hst, ?_⟩
    rw [show Sheets.discr (fun j => v k s j i) = _ from
      Sheets.discr_comp (fun j => (F (φ k)).v ((S (φ k)).list s j) i) (e (φ k))]
    exact hb
  have hw : Tendsto (fun k => (w (φ k)).val) atTop (𝓝 (D.X z).w.val) :=
    (D.basepoint.tendsto z).comp (ho.comp hφ.tendsto_atTop)
  obtain ⟨ψ, u, U, hψ, hu, hU, hE⟩ := limit_marked v a hb ha ht (fun k => w (φ k)) (D.X z).w hw hK
  refine ⟨φ ∘ ψ, hφ.comp hψ, n, m, fun k => a (ψ k), fun k => F (φ (ψ k)), u, U,
    fun k => range_of_rows _ _ _ _ (ha (ψ k)), hu, ?_, ?_, hE.satisfies⟩
  · exact hU.congr' (Eventually.of_forall fun k => labeled_rows _ _ _ _)
  obtain ⟨i, h⟩ := hE.1
  exact fun j l hl => h (congrFun hl i)

end
end ZilberPink.Energy.Characters.Family
