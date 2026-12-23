import ZilberPink.PlaneCurves.Fibers
import Mathlib.RingTheory.Nullstellensatz

/-!
# Polynomial equations from a prescribed set of limits
-/

/-!
## Recovering a pole equation from the finite projective fiber

Take the affine cone in the second factor and use the reciprocal coordinate
in the first. The Nullstellensatz supplies a common multiplicity for the
allowed slopes on the central fiber. No smoothness or reducedness of that
fiber is required.
-/

namespace ZilberPink.Legendre.CM.PoleLimits

open Set MvPolynomial Node.HeckeTarget
noncomputable section

/-- The second and third coordinates represent the projective pair [y:1]. -/
def poleCone (A : Set (ℂ × ℂ)) : Set (Fin 3 → ℂ) :=
  {w | ∃ z ∈ A, z.1 ≠ 0 ∧ ∃ s : ℂ, w = ![z.1⁻¹, s * z.2, s]}

/-- The fiber at infinity of the cone closure over the algebraic numbers. -/
def poleBoundary (A : Set (ℂ × ℂ)) : Set (Fin 3 → ℂ) :=
  {w ∈ zeroLocus ℂ (vanishingIdeal Coeff (poleCone A)) | w 0 = 0}

private theorem power_dvd_on {I : Type} [Finite I] {V : Set (I → ℂ)}
    {p q : MvPolynomial I Coeff}
    (h : ∀ w ∈ zeroLocus ℂ (vanishingIdeal Coeff V), aeval w p = 0 → aeval w q = 0) :
    ∃ (n : ℕ) (r : MvPolynomial I Coeff), 0 < n ∧
      ∀ w ∈ V, aeval w q ^ n = aeval w p * aeval w r := by
  let J := vanishingIdeal Coeff V ⊔ Ideal.span {p}
  have hz : q ∈ vanishingIdeal Coeff (zeroLocus ℂ J) := by
    intro w hw
    have hp : Ideal.span {p} ≤ J := le_sup_right
    exact h w (zeroLocus_anti_mono le_sup_left hw) (hw p (hp (Ideal.subset_span rfl)))
  rw [vanishingIdeal_zeroLocus_eq_radical] at hz
  obtain ⟨n, hn⟩ := hz
  have hn' : q ^ (n + 1) ∈ J := by rw [pow_succ]; exact J.mul_mem_right _ hn
  obtain ⟨u, hu, v, hv, he⟩ := Submodule.mem_sup.mp hn'
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hv
  refine ⟨n + 1, r, Nat.zero_lt_succ _, fun w hw => ?_⟩
  rw [← map_pow, ← he, map_add, hu w hw, zero_add, map_mul]

/-- A finite list of algebraic slopes covering the projective fiber yields
a single equation on the whole projection. Each allowed slope occurs. -/
theorem exists_fiber_of_poleBoundary {A : Set (ℂ × ℂ)} {L : Set ℂ}
    (hf : L.Finite) (ha : ∀ a ∈ L, IsAlgebraic ℚ a)
    (h : ∀ w ∈ poleBoundary A, ∃ a ∈ L, w 1 = w 2 * a) :
    ∃ F : Fiber, range F.a = L ∧ ∀ z ∈ A, F.On z.1 z.2 := by
  classical
  letI := hf.fintype
  let c : L → Coeff := fun a => ⟨a.val, mem_algebraicClosure_iff.mpr (ha _ a.property)⟩
  let q : MvPolynomial (Fin 3) Coeff := ∏ a, (X 1 - X 2 * C (c a))
  have hq (w : Fin 3 → ℂ) : aeval w q = ∏ a : L, (w 1 - w 2 * a.val) := by
    simp only [q, map_prod, map_sub, map_mul, aeval_X, aeval_C]
    rfl
  obtain ⟨n, r, hn, hr⟩ := power_dvd_on (V := poleCone A) (p := X 0) (q := q) (by
    intro w hw he
    rw [aeval_X] at he
    obtain ⟨a, ha, hw'⟩ := h w ⟨hw, he⟩
    rw [hq]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨a, ha⟩ : L)) (sub_eq_zero.mpr hw'))
  let e := (Fintype.equivFin (Fin n × L)).symm
  let F : Fiber := ⟨_, fun i => (e i).2.val, r⟩
  refine ⟨F, ?_, fun z hz hx s => ?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨i, rfl⟩
      exact (e i).2.property
    intro a ha
    obtain ⟨i, hi⟩ := e.surjective (⟨0, hn⟩, ⟨a, ha⟩)
    exact ⟨i, congrArg (fun b : Fin n × L => b.2.val) hi⟩
  let w := ![z.1⁻¹, s * z.2, s]
  have hh := hr w ⟨z, hz, hx, s, rfl⟩
  rw [hq, aeval_X] at hh
  change (∏ a : L, (s * z.2 - s * a.val)) ^ n = z.1⁻¹ * aeval w r at hh
  change z.1 * (∏ i, s * (z.2 - (e i).2.val)) = aeval w r
  rw [Equiv.prod_comp e (fun b => s * (z.2 - b.2.val)), Fintype.prod_prod_type]
  simp only [mul_sub, Finset.prod_const, Finset.card_fin]
  rw [hh, ← mul_assoc, mul_inv_cancel₀ hx, one_mul]

end
end ZilberPink.Legendre.CM.PoleLimits

/-!
## Comparing the arithmetic pole fiber with ordinary complex limits

The cone over the image of two regular functions is an algebraic
projection. Its Zariski closure equals its ordinary closure. Invariance
under automorphisms fixing the algebraic numbers descends the closure.
-/

namespace ZilberPink.Legendre.CM.PoleLimits

open Set Coordinates MvPolynomial Node.HeckeTarget TriangleCusp
noncomputable section

private def vec {d : ℕ} (x : (target d).X) : Vec d := (AffinePrincipal.back 1 x).val

@[simp] private theorem vec_into {d : ℕ} (x : Vec d) : vec (into x) = x := by
  simp only [vec, into, AffinePrincipal.back_into]

@[simp] private theorem into_vec {d : ℕ} (x : (target d).X) : into (vec x) = x :=
  AffinePrincipal.into_back 1 x

private theorem dehom {d : ℕ} (P : MvPolynomial (Fin (d + 1)) Coeff) (v : Vec d) :
    aeval v (bind₁ (Fin.cons 1 X) P) = eval (Fin.cons 1 v) (P.map (algebraMap Coeff ℂ)) := by
  rw [← eval₂_eq_eval_map, ← aeval_def, aeval_bind₁]
  congr 2
  funext i
  induction i using Fin.cases <;> simp

private theorem arithmetic_hull_subset {d : ℕ} {B : Set (Vec d)}
    (hs : ∀ (σ : ArithmeticAut) w, w ∈ B → σ ∘ w ∈ B)
    {w : Vec d} (hw : w ∈ zeroLocus ℂ (vanishingIdeal Coeff B)) :
    into w ∈ closure (into '' B) := by
  let N := (target d).M
  have hS : Chow.DefinedOverAlgebraics N.chow (closure (into '' B)) := by
    apply (stable_target d).defined_of_mapsTo isClosed_closure
    intro σ
    have hm : MapsTo ((stable_target d).act σ) (into '' B) (into '' B) := by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨_, hs σ v hv, into_equivariant σ v⟩
    exact hm.closure ((stable_target d).act σ).continuous
  obtain ⟨F, hF, he⟩ := hS
  rw [he]
  refine ⟨mem_univ _, fun p hp => ?_⟩
  obtain ⟨⟨k, hk⟩, ha⟩ := hF p hp
  obtain ⟨P, hP⟩ := Chow.exists_algebraic_lift ha
  let q : MvPolynomial (Fin d) Coeff := bind₁ (Fin.cons 1 X) P
  have heq (v : Vec d) : aeval v q = eval (Fin.cons 1 v) p := by
    rw [← hP]
    exact dehom P v
  have heq' (v : Vec d) : aeval v q = 0 ↔ eval (N.rep (into v)) p = 0 := by
    rw [heq, ← show N.chart (0 : Fin (d + 1)) (into v) = Fin.cons 1 v from
      AffinePrincipal.chart_into _ _]
    exact N.chart_zero_homogeneous hk (AffinePrincipal.nonzero _ _)
  apply (heq' w).mp
  apply hw q
  intro v hv
  exact (heq' v).mpr ((he.subset (subset_closure (mem_image_of_mem into hv))).2 p hp)

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n}

private theorem projected_closure {Z : Set X} (hc : IsClosed Z) {f : X → (target d).X}
    (hf : M.RegularInCharts (target d).M f) {w : Vec d}
    (hw : into w ∈ closure (f '' Z)) : w ∈ closure (vec '' (f '' Z)) := by
  letI := M.noetherian
  obtain ⟨C, hC, hcl, hir, rfl⟩ := TopologicalSpace.NoetherianSpace.exists_finite_set_isClosed_irreducible hc
  have hu : closure (f '' ⋃₀ C) ⊆ ⋃ B ∈ C, closure (f '' B) := by
    refine closure_minimal ?_ (hC.isClosed_biUnion fun _ _ => isClosed_closure)
    rintro _ ⟨x, ⟨B, hB, hx⟩, rfl⟩
    exact mem_iUnion₂.mpr ⟨B, hB, subset_closure ⟨x, hx, rfl⟩⟩
  obtain ⟨B, hB, hb⟩ := mem_iUnion₂.mp (hu hw)
  let Y : Subvariety X := ⟨B, hir B hB, hcl B hB⟩
  let N := (target d).M
  have hx : N.point (into w) ∈ N.value ⁻¹' (hf.imageClosure Y : Set (target d).X) := hb
  rw [hf.imageClosure_classical] at hx
  have ht : Continuous (vec ∘ N.value) :=
    continuous_subtype_val.comp (AffinePrincipal.points (1 : PrimeChart.Pol d)).symm.continuous
  have hh : MapsTo (vec ∘ N.value) (N.point '' (f '' B)) (vec '' (f '' ⋃₀ C)) := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, ⟨B, hB, hx⟩, rfl⟩, rfl⟩
  have := hh.closure ht hx
  change vec (into w) ∈ _ at this
  rwa [vec_into] at this

private abbrev P := (target 2).M
private abbrev T := (target 3).M

private def coneGraph : Set (P.Product T) :=
  {x | vec x.fst 0 * vec x.snd 0 = 1 ∧ vec x.snd 1 = vec x.snd 2 * vec x.fst 1}

private theorem closed_coneGraph : IsClosed coneGraph := by
  let K := P.segre T
  let k := @Segre.index 3 4
  have h (x : P.Product T) : K.rep x (k 0 0) ≠ 0 :=
    (P.segre_nonzero_iff T).mpr ⟨AffinePrincipal.nonzero _ _, AffinePrincipal.nonzero _ _⟩
  have hl (x : P.Product T) (i : Fin 2) : K.chart (k 0 0) x (k i.succ 0) = vec x.fst i :=
    congrFun (P.segre_chart_col T (AffinePrincipal.nonzero _ x.snd)) i.succ
  have hr (x : P.Product T) (i : Fin 3) : K.chart (k 0 0) x (k 0 i.succ) = vec x.snd i :=
    congrFun (P.segre_chart_row T (AffinePrincipal.nonzero _ x.fst)) i.succ
  let L (i : Fin 2) : PrimeChart.Pol ((target 2).n * (target 3).n) := MvPolynomial.X (k i.succ 0)
  let R (i : Fin 3) : PrimeChart.Pol ((target 2).n * (target 3).n) := MvPolynomial.X (k 0 i.succ)
  have hc := (K.isClosed_chart_equation (k 0 0) (L 0 * R 0 - 1)).inter
    (K.isClosed_chart_equation (k 0 0) (R 1 - R 2 * L 1))
  simpa only [coneGraph, L, R, h, ne_eq, not_false_eq_true, true_implies, map_sub,
    map_mul, map_one, eval_X, sub_eq_zero, hl, hr, setOf_and] using hc

/-- For an invariant regular image of a closed algebraic set, cone boundary
points are ordinary complex limits. -/
theorem poleBoundary_subset_closure {Z : Set X} (hc : IsClosed Z) (f : X → ℂ × ℂ)
    (hf : M.RegularInCharts (target 2).M (fun x => into ![(f x).1, (f x).2]))
    (hs : ∀ (σ : ArithmeticAut) z, z ∈ f '' Z → (σ z.1, σ z.2) ∈ f '' Z) :
    poleBoundary (f '' Z) ⊆ closure (poleCone (f '' Z)) := by
  let g : M.Product T → P.Product T := fun x => ⟨into ![(f x.fst).1, (f x.fst).2], x.snd⟩
  have hg : (M.segre T).RegularInCharts (P.segre T) g :=
    (hf.comp (M.regular_fst T)).segreMk (M.regular_snd T)
  let V := ProjectiveModel.Product.fst ⁻¹' Z ∩ g ⁻¹' coneGraph
  have hv : IsClosed V := (hc.preimage (M.regular_fst T).continuous).inter
    (closed_coneGraph.preimage hg.continuous)
  have he : ProjectiveModel.Product.snd '' V = into '' poleCone (f '' Z) := by
    apply Subset.antisymm
    · rintro _ ⟨x, ⟨hx, h⟩, rfl⟩
      simp only [mem_preimage, coneGraph, mem_setOf_eq, g, vec_into] at h
      change (f x.fst).1 * vec x.snd 0 = 1 ∧ vec x.snd 1 = vec x.snd 2 * (f x.fst).2 at h
      refine ⟨vec x.snd, ⟨_, ⟨x.fst, hx, rfl⟩, left_ne_zero_of_mul_eq_one h.1, vec x.snd 2, ?_⟩,
        into_vec _⟩
      funext i
      fin_cases i
      · exact eq_inv_of_mul_eq_one_right h.1
      · exact h.2
      rfl
    rintro _ ⟨w, ⟨z, ⟨x, hx, rfl⟩, hn, s, rfl⟩, rfl⟩
    refine ⟨⟨x, into ![(f x).1⁻¹, s * (f x).2, s]⟩, ⟨hx, ?_⟩, rfl⟩
    simp only [mem_preimage, coneGraph, mem_setOf_eq, g, vec_into]
    exact ⟨mul_inv_cancel₀ hn, rfl⟩
  have hσ (σ : ArithmeticAut) (w) (hw : w ∈ poleCone (f '' Z)) : σ ∘ w ∈ poleCone (f '' Z) := by
    obtain ⟨z, hz, hn, s, rfl⟩ := hw
    refine ⟨_, hs σ z hz, (map_ne_zero σ).mpr hn, σ s, ?_⟩
    funext i
    fin_cases i
    · exact map_inv₀ σ z.1
    · exact map_mul σ s z.2
    rfl
  intro w hw
  have hi := arithmetic_hull_subset hσ hw.1
  rw [← he] at hi
  have hh := projected_closure hv (M.regular_snd T) hi
  simpa only [he, image_image, vec_into, image_id'] using hh

open Filter
open scoped Topology

private theorem slopes_of_limits {A : Set (ℂ × ℂ)} {L : Set ℂ} (hl : L.Finite)
    (h : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ z ∈ A, B < ‖z.1‖ → ∃ a ∈ L, ‖z.2 - a‖ < ε)
    {w : Vec 3} (hw : w ∈ closure (poleCone A)) (h₀ : w 0 = 0) :
    ∃ a ∈ L, w 1 = w 2 * a := by
  haveI := hl.to_subtype
  by_contra! hh
  have he (a : L) : ∀ᶠ ε : ℝ in 𝓝 0, ‖w 2‖ * ε < ‖w 1 - w 2 * a.val‖ := by
    apply (continuous_const.mul continuous_id).continuousAt.eventually_lt continuousAt_const
    simpa using norm_pos_iff.mpr (sub_ne_zero.mpr (hh _ a.property))
  obtain ⟨ε, hε, hd⟩ := ((show ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε from self_mem_nhdsWithin).and
    ((eventually_all.mpr he).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨B, hb⟩ := h ε hε
  let W : Set (Vec 3) := {v | 1 ≤ B * ‖v 0‖} ∪
    ⋃ a : L, {v | ‖v 1 - v 2 * a.val‖ ≤ ‖v 2‖ * ε}
  have hc : IsClosed W := (isClosed_le continuous_const (by fun_prop)).union
    (isClosed_iUnion_of_finite fun _ => isClosed_le (by fun_prop) (by fun_prop))
  have hm : poleCone A ⊆ W := by
    rintro v ⟨z, hz, hn, s, rfl⟩
    rcases le_or_gt ‖z.1‖ B with ht | ht
    · left
      change 1 ≤ B * ‖z.1⁻¹‖
      rwa [norm_inv, le_mul_inv_iff₀ (norm_pos_iff.mpr hn), one_mul]
    right
    obtain ⟨a, ha, he⟩ := hb z hz ht
    refine mem_iUnion_of_mem (⟨a, ha⟩ : L) ?_
    change ‖s * z.2 - s * a‖ ≤ ‖s‖ * ε
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left he.le (norm_nonneg _)
  rcases closure_minimal hm hc hw with h₁ | h₁
  · change 1 ≤ B * ‖w 0‖ at h₁
    norm_num [h₀] at h₁
  obtain ⟨a, ha⟩ := mem_iUnion.mp h₁
  exact (hd a).not_ge ha

/-- Ordinary convergence toward a finite set of slopes gives the equation
needed at both archimedean and nonarchimedean places. -/
theorem exists_fiber_of_limits {Z : Set X} (hc : IsClosed Z) (f : X → ℂ × ℂ)
    (hf : M.RegularInCharts (target 2).M (fun x => into ![(f x).1, (f x).2]))
    (hs : ∀ (σ : ArithmeticAut) z, z ∈ f '' Z → (σ z.1, σ z.2) ∈ f '' Z)
    {L : Set ℂ} (hl : L.Finite) (ha : ∀ a ∈ L, IsAlgebraic ℚ a)
    (h : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, ∀ x ∈ Z, B < ‖(f x).1‖ →
      ∃ a ∈ L, ‖(f x).2 - a‖ < ε) :
    ∃ F : Fiber, range F.a = L ∧ ∀ x ∈ Z, F.On (f x).1 (f x).2 := by
  have hh : ∀ w ∈ poleBoundary (f '' Z), ∃ a ∈ L, w 1 = w 2 * a := by
    intro w hw
    refine slopes_of_limits hl ?_ (poleBoundary_subset_closure hc f hf hs hw) hw.2
    intro ε hε
    obtain ⟨B, hb⟩ := h ε hε
    refine ⟨B, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hb x hx
  obtain ⟨F, hF, he⟩ := exists_fiber_of_poleBoundary hl ha hh
  exact ⟨F, hF, fun x hx => he _ (mem_image_of_mem _ hx)⟩

end
end ZilberPink.Legendre.CM.PoleLimits
