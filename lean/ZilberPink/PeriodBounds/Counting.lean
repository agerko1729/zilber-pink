import ZilberPink.MixedImageFinite
import ZilberPink.PeriodBounds.SurfaceArcs
import ZilberPink.PointBounds.Plots

/-!
# Rational values of an analytic arc

When two coordinates have no polynomial relation as germs, a common
denominator and the two corresponding numerators give three integer
witnesses. They determine both coordinate values uniquely. The count
concerns distinct parameters of the arc.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Filter IncidenceCount
open scoped Topology
noncomputable section

variable {m : ℕ}

/-- A single nonzero integer clears every entry. The bound applies
to that integer and all the cleared entries. -/
def BoundedRatios (v : Vec m) (H : ℝ) : Prop :=
  ∃ d : ℤ, d ≠ 0 ∧ ‖(d : ℂ)‖ ≤ H ∧ ∀ j, ∃ a : ℤ, (d : ℂ) * v j = a ∧ ‖(a : ℂ)‖ ≤ H

private def ratioLocus : Set (Fin (3+2) → ℂ) :=
  {x | x (Fin.castAdd 2 (0 : Fin 3)) ≠ 0 ∧ ∀ j : Fin 2,
    x (Fin.castAdd 2 (0 : Fin 3)) * x (Fin.natAdd 3 j) = x (Fin.castAdd 2 j.succ)}

private theorem mem_ratioLocus (w : Vec 3) (x : Vec 2) :
    Fin.append w x ∈ ratioLocus ↔ w 0 ≠ 0 ∧ ∀ j, w 0 * x j = w j.succ := by
  simp only [ratioLocus, mem_setOf_eq, Fin.append_left, Fin.append_right]

open ArithmeticDerivation AffineTest in
private def ratioFamily : Family 3 2 0 where
  locus := ratioLocus
  test := (Test.eq (Expression.proj _) (Expression.const 0)).compl.inter
    (Test.forall' fun j : Fin 2 => Test.eq ((Expression.proj _).mul (Expression.proj _)) (Expression.proj _))
  constants := ∅
  bound := by
    intro w x hx
    obtain ⟨hn, he⟩ := (mem_ratioLocus w x).mp hx
    have hh : directions ((↑(∅ : Finset ℂ) : Set ℂ) ∪ Set.range w) x = ⊥ := by
      apply bot_unique
      rintro _ ⟨δ,hδ,rfl⟩
      have hw (j) : δ (w j) = 0 := hδ _ (Or.inr (mem_range_self j))
      change δ ∘ x = 0
      funext j
      have hv := congrArg δ (he j)
      rw [δ.leibniz, hw, hw, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hv
      exact (mul_eq_zero.mp hv).resolve_left hn
    rw [hh, finrank_bot]

private theorem BoundedRatios.pair {v : Vec m} {H : ℝ}
    (hv : BoundedRatios v H) (f : Fin 2 → Fin m) :
    ∃ w : Fin 3 → ℤ, (∀ j, ‖(w j : ℂ)‖ ≤ H) ∧
      Fin.append (fun j => (w j : ℂ)) (v ∘ f) ∈ ratioFamily.locus := by
  obtain ⟨d,hd,hh,ha⟩ := hv
  choose a he hb using ha
  let w : Fin 3 → ℤ := Fin.cons d (a ∘ f)
  refine ⟨w, Fin.cases hh (fun j => hb (f j)), (mem_ratioLocus ..).mpr ?_⟩
  exact ⟨Int.cast_ne_zero.mpr hd, fun j => he (f j)⟩

open MvPolynomial in
private theorem arc_relations_or_pair (v : ℂ → Vec m) :
    (∃ U ∈ 𝓝 (0 : ℂ), ∃ b, ∀ J : Finset (Fin m), 1 < J.card →
      Dependent (fun t : U => v t.val) b J) ∨
    ∃ f : Fin 2 → Fin m, ∀ q : MvPolynomial (Fin 2) ℂ,
      (∀ᶠ t in 𝓝 0, eval (v t ∘ f) q = 0) → q = 0 := by
  classical
  by_cases h : ∃ f : Fin 2 → Fin m, ∀ q : MvPolynomial (Fin 2) ℂ,
      (∀ᶠ t in 𝓝 0, eval (v t ∘ f) q = 0) → q = 0
  · exact Or.inr h
  left
  push Not at h
  let I := {J : Finset (Fin m) // 1 < J.card}
  have hp (J : I) : ∃ p : MvPolynomial (Fin m) ℂ, p ≠ 0 ∧
      p.vars ⊆ J.val ∧ ∀ᶠ t in 𝓝 0, eval (v t) p = 0 := by
    let e := (Fintype.equivFin J.val).symm
    have hc : 2 ≤ Fintype.card J.val := by rw [Fintype.card_coe]; exact J.property
    let f : Fin 2 → Fin m := Subtype.val ∘ e ∘ Fin.castLE hc
    have hf : Function.Injective f :=
      Subtype.val_injective.comp (e.injective.comp (Fin.castLE_injective hc))
    obtain ⟨q,he,hn⟩ := h f
    refine ⟨rename f q, fun hh => hn (rename_injective f hf (hh.trans (map_zero _).symm)), ?_, ?_⟩
    · intro j hj
      obtain ⟨i,_,rfl⟩ := mem_vars_rename _ _ hj
      exact (e (Fin.castLE hc i)).property
    simpa only [eval_rename] using he
  choose p hn hv he using hp
  let U := {t | ∀ J : I, eval (v t) (p J) = 0}
  obtain ⟨b,hb⟩ := (finite_range (fun J : I => (p J).totalDegree)).bddAbove
  refine ⟨U, eventually_all.mpr he, b, fun J hJ => ?_⟩
  let i : I := ⟨J,hJ⟩
  exact ⟨p i, hn i, hb (mem_range_self i), hv i, fun t => t.property i⟩

/-- Either the image lies locally in an algebraic set of dimension at most
one, or the exponent on the parameter count is independent of the
exponent on the rational height. -/
theorem rational_arc_alternative {v : ℂ → Vec m} (hv : AnalyticAt ℂ v 0) :
    (∃ U ∈ 𝓝 (0 : ℂ), ∃ b, ∀ J : Finset (Fin m), 1 < J.card →
      Dependent (fun t : U => v t.val) b J) ∨
    ∀ k : ℕ, ∃ R : ℝ, 0 < R ∧ ∃ B : ℝ, ∀ H ≥ B, ∀ E : Finset ℂ,
      (∀ t ∈ E, ‖t‖ ≤ R ∧ BoundedRatios (v t) (H^k)) → (E.card : ℝ) ≤ H^120 := by
  classical
  rcases arc_relations_or_pair v with h | ⟨f,hf⟩
  · exact Or.inl h
  right
  intro k
  let x : ℂ → Vec 2 := fun t => v t ∘ f
  have hx : AnalyticAt ℂ x 0 := analyticAt_pi_iff.mpr fun j => analyticAt_pi_iff.mp hv (f j)
  obtain ⟨R,hR,B,hB⟩ := ratioFamily.local_count k x hx hf
  refine ⟨R,hR,B,fun H hH E hE => ?_⟩
  choose w hw he using fun t : E => (hE t.val t.property).2.pair f
  have hb := hB H hH E Finset.univ Subtype.val w Subtype.val_injective.injOn
    (fun t _ => (hE t.val t.property).1) (fun t _ => hw t) (fun t _ => he t)
  simpa only [Finset.card_univ,Fintype.card_coe,show 15*2^3 = 120 by decide] using hb

end
end ZilberPink.Coordinates.HorizontalDimension

/-!
## Counting image points with rational witnesses

A finite cover suffices even when the pieces overlap or a point has
several witnesses. The pieces can come from ultrafilters concentrating
on a subset of a compact space.
-/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Filter
open scoped Topology
noncomputable section

variable {X Z : Type} {m : ℕ}

theorem BoundedRatios.mono {v : Vec m} {H K : ℝ} (h : BoundedRatios v H)
    (hK : H ≤ K) : BoundedRatios v K := by
  obtain ⟨d,hd,he,ha⟩ := h
  refine ⟨d,hd,he.trans hK,fun j => ?_⟩
  obtain ⟨a,hy,hb⟩ := ha j
  exact ⟨a,hy,hb.trans hK⟩

private theorem BoundedRatios.floor {v : Vec m} {H : ℝ} (h : BoundedRatios v H) :
    BoundedRatios v (⌊H⌋₊ : ℝ) := by
  have hl (d : ℤ) (hd : ‖(d : ℂ)‖ ≤ H) : ‖(d : ℂ)‖ ≤ (⌊H⌋₊ : ℝ) := by
    rw [Complex.norm_intCast, ← Int.cast_abs, ← Nat.cast_natAbs] at hd ⊢
    exact Nat.cast_le.mpr (Nat.le_floor hd)
  obtain ⟨d,hd,he,ha⟩ := h
  refine ⟨d,hd,hl d he,fun j => ?_⟩
  obtain ⟨a,hy,hb⟩ := ha j
  exact ⟨a,hy,hl a hb⟩

/-- Count distinct images with at least one witness meeting the height cutoff.
The threshold and multiplicative constant may depend on the exponent k. -/
def ImageBound (g : Z → X) (w : Z → Vec m) (k : ℕ) (S : Set Z) : Prop :=
  ∃ B : ℝ, 1 ≤ B ∧ ∀ H ≥ B, ∀ E : Finset X,
    (∀ x ∈ E, ∃ z ∈ S, g z = x ∧ BoundedRatios (w z) (H^k)) → (E.card : ℝ) ≤ B*H^120

namespace ImageBound

variable {g : Z → X} {w : Z → Vec m} {k : ℕ} {S T : Set Z}

theorem mono (h : ImageBound g w k S) (hs : T ⊆ S) : ImageBound g w k T := by
  obtain ⟨B,hB,h⟩ := h
  refine ⟨B,hB,fun H hH E hE => h H hH E ?_⟩
  intro x hx
  obtain ⟨z,hz,he⟩ := hE x hx
  exact ⟨z,hs hz,he⟩

theorem finite_cover {ι : Type} (J : Finset ι) (D : ι → Set Z)
    (hc : ∀ z ∈ S, ∃ i ∈ J, z ∈ D i)
    (hb : ∀ i ∈ J, ImageBound g w k (D i)) : ImageBound g w k S := by
  classical
  choose B hB h using fun i : J => hb i.val i.property
  have h₀ (i : J) : 0 ≤ B i := zero_le_one.trans (hB i)
  let C := ∑ i, B i
  refine ⟨max 1 C, le_max_left .., fun H hH E hE => ?_⟩
  have hpos : 0 ≤ H := zero_le_one.trans ((le_max_left ..).trans hH)
  let A (i : J) := E.filter (fun x => ∃ z ∈ D i.val, g z = x ∧ BoundedRatios (w z) (H^k))
  have ha (i : J) : ((A i).card : ℝ) ≤ B i*H^120 := by
    have hi : B i ≤ C := Finset.single_le_sum (fun j _ => h₀ j) (Finset.mem_univ i)
    exact h i H (hi.trans ((le_max_right ..).trans hH)) (A i) (fun _ hx => (Finset.mem_filter.mp hx).2)
  have he : E ⊆ Finset.univ.biUnion A := by
    intro x hx
    obtain ⟨z,hz,hy⟩ := hE x hx
    obtain ⟨i,hi,hd⟩ := hc z hz
    exact Finset.mem_biUnion.mpr ⟨⟨i,hi⟩, Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx,z,hd,hy⟩⟩
  calc
    (E.card : ℝ) ≤ ∑ i, ((A i).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card he).trans Finset.card_biUnion_le
    _ ≤ ∑ i, B i*H^120 := Finset.sum_le_sum fun i _ => ha i
    _ ≤ max 1 C*H^120 := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (le_max_right ..) (pow_nonneg hpos _)

/-- Each ultrafilter concentrating on the sample may select its own piece.
There is no ambient openness requirement on the chosen pieces. -/
theorem of_ultrafilters [TopologicalSpace Z] {K : Set Z} (hK : IsCompact K) (hS : S ⊆ K)
    (h : ∀ G : Ultrafilter Z, S ∈ G → ∀ z ∈ K, (G : Filter Z) ≤ 𝓝 z →
      ∃ U ∈ G, ImageBound g w k U) : ImageBound g w k S := by
  let I := {U : Set Z // ImageBound g w k U}
  obtain ⟨J,hJ⟩ := finite_cover_of_ultra (𝓟 S) (fun i : I => i.val) (by
    intro G hG
    obtain ⟨z,hz,hlim⟩ := hK.ultrafilter_le_nhds G (hG.trans (principal_mono.mpr hS))
    obtain ⟨U,hu,hb⟩ := h G (le_principal_iff.mp hG) z hz hlim
    exact ⟨⟨U,hb⟩,hu⟩)
  exact finite_cover J (fun i : I => i.val) hJ (fun i _ => i.property)

/-- Minimize the integral cutoff among all witnesses of the same point.
Arbitrary height exponents with fixed counting exponent then give subpower
growth for the number of distinct image points. -/
theorem subpower (h : ∀ k : ℕ, ImageBound g w k S) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 ≤ H →
      let A := {x | ∃ z ∈ S, g z = x ∧ BoundedRatios (w z) H}
      A.Finite ∧ (A.ncard : ℝ) ≤ C*H^ε := by
  let D (x : X) := {n : ℕ | ∃ z ∈ S, g z = x ∧ BoundedRatios (w z) n}
  have he (H : ℝ) (hH : 1 ≤ H) (x : X) :
      (∃ z ∈ S, g z = x ∧ BoundedRatios (w z) H) ↔
        (D x).Nonempty ∧ ((sInf (D x) : ℕ) : ℝ) ≤ H := by
    constructor
    · rintro ⟨z,hz,hy,hw⟩
      have hm : ⌊H⌋₊ ∈ D x := ⟨z,hz,hy,hw.floor⟩
      exact ⟨⟨_,hm⟩, (Nat.cast_le.mpr (Nat.sInf_le hm)).trans (Nat.floor_le (zero_le_one.trans hH))⟩
    rintro ⟨hn,hb⟩
    obtain ⟨z,hz,hy,hw⟩ := Nat.sInf_mem hn
    exact ⟨z,hz,hy,hw.mono hb⟩
  obtain ⟨C,hC,hb⟩ := ProjectiveModel.subpower_of_card_bounds (C := 120)
    (P := fun x => (D x).Nonempty) (D := fun x => sInf (D x)) (by
      intro k
      obtain ⟨B,hB,hk⟩ := h k
      refine ⟨B,hB,fun H hH E hE => hk H hH E ?_⟩
      exact fun x hx => (he (H^k) (one_le_pow₀ (hB.trans hH)) x).mpr (hE x hx)) ε hε
  refine ⟨C,hC,fun H hH => ?_⟩
  simpa only [he H hH] using hb H hH

end ImageBound
end
end ZilberPink.Coordinates.HorizontalDimension

/-! ## Counting distinct base images along a germ of a joint curve -/

namespace ZilberPink.Coordinates.HorizontalDimension

open Set Filter EndHodge
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {B : ModelObj} {r n : ℕ}

private theorem card_of_arc {X : Type} (f : ℂ → X) (p : ℂ → Prop) (H : ℝ)
    (h : ∀ E : Finset ℂ, (∀ t ∈ E, p t) → (E.card : ℝ) ≤ H)
    (E : Finset X) (he : ∀ x ∈ E, ∃ t, f t = x ∧ p t) : (E.card : ℝ) ≤ H := by
  classical
  choose g hg hp using fun x : E => he x x.property
  have hi : Function.Injective g := by
    intro x y hh
    exact Subtype.ext ((hg x).symm.trans ((congrArg f hh).trans (hg y)))
  have hb := h (Finset.univ.image g) (by
    rintro t ht
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht
    exact hp x)
  simpa only [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_coe] using hb

def pairValue (z : B.M.Points × Mat (r*r)) : B.X := B.M.value z.1

def pairEntries (z : B.M.Points × Mat (r*r)) : Vec ((r*r)*(r*r)) := pack z.2

private theorem AlongArc.alternative {G : Ultrafilter (B.M.Points × Mat (r*r))}
    (h : AlongArc B r G) (k : ℕ) :
    DimAtMost (G : Filter (B.M.Points × Mat (r*r))) (pairEntries (B := B)) 1 ∨
      ∃ U ∈ (G : Filter (B.M.Points × Mat (r*r))), ∃ L : ℝ, ∀ H ≥ L, ∀ E : Finset B.X,
        (∀ x ∈ E, ∃ z ∈ U, pairValue z = x ∧ BoundedRatios (pairEntries z) (H^k)) →
        (E.card : ℝ) ≤ H^120 := by
  obtain ⟨f, hf, hG⟩ := h
  let v := pairEntries ∘ f
  have hv : AnalyticAt ℂ v 0 :=
    ((unpackEquiv (r*r)).symm.toLinearMap.toContinuousLinearMap.analyticAt _).comp hf
  rcases rational_arc_alternative hv with ⟨U, hu, b, hb⟩ | h
  · left
    refine ⟨f '' U, hG U hu, b, fun J hJ => ?_⟩
    obtain ⟨p,hp,hv,hd,he⟩ := hb J hJ
    refine ⟨p,hp,hv,hd,?_⟩
    rintro ⟨w,t,ht,rfl⟩
    exact he ⟨t,ht⟩
  right
  obtain ⟨R,hR,L,hL⟩ := h k
  let U := Metric.closedBall (0 : ℂ) R
  refine ⟨f '' U, hG U (Metric.closedBall_mem_nhds _ hR), L, fun H hH E hE => ?_⟩
  apply card_of_arc (pairValue ∘ f) _ _ (hL H hH) E
  intro x hx
  obtain ⟨_,⟨t,ht,rfl⟩,he,hv⟩ := hE x hx
  exact ⟨t,he,by simpa only [U, Metric.mem_closedBall, dist_zero_right] using ht,hv⟩

private theorem constant_bound {G : Ultrafilter (B.M.Points × Mat (r*r))} (k : ℕ) {x : B.X}
    (h : ∀ᶠ z in (G : Filter (B.M.Points × Mat (r*r))), pairValue z = x) :
    ∃ U ∈ G, ImageBound (pairValue (B := B)) pairEntries k U := by
  classical
  refine ⟨_, h, 1, le_rfl, fun H hH E hE => ?_⟩
  have he : E ⊆ {x} := by
    intro y hy
    obtain ⟨z,hz,he,_⟩ := hE y hy
    exact Finset.mem_singleton.mpr (he.symm.trans hz)
  have h₁ : E.card ≤ 1 := by simpa using Finset.card_le_card he
  rw [one_mul]
  exact (show (E.card : ℝ) ≤ 1 by exact_mod_cast h₁).trans (one_le_pow₀ hH)

theorem AlongArc.bound {G : Ultrafilter (B.M.Points × Mat (r*r))} {x : B.X} (k : ℕ)
    (h : (∀ᶠ z in (G : Filter (B.M.Points × Mat (r*r))), pairValue z = x) ∨ AlongArc B r G)
    (h₁ : DimAtMost (G : Filter (B.M.Points × Mat (r*r))) pairEntries 1 →
      ∀ᶠ z in (G : Filter (B.M.Points × Mat (r*r))), pairValue z = x) :
    ∃ U ∈ G, ImageBound (pairValue (B := B)) pairEntries k U := by
  rcases h with hc | ha
  · exact constant_bound k hc
  rcases ha.alternative k with hd | ⟨U,hu,L,hL⟩
  · exact constant_bound k (h₁ hd)
  refine ⟨U,hu,max 1 L,le_max_left ..,fun H hH E hE => ?_⟩
  have hh := hL H ((le_max_right _ _).trans hH) E hE
  exact hh.trans (le_mul_of_one_le_left (by positivity) (le_max_left ..))

theorem DimAtMost.regular_family {I : Type} {l : Filter I} {P : I → Mat n} {C : ModelObj}
    {T : Subvariety C.X} {A : C.X → Mat n} {d : ℕ} (hT : sdim T ≤ (d : ℤ)) (hA : RegularMatrix C A)
    (hm : ∀ᶠ t in l, P t ∈ A '' (T : Set C.X)) :
    DimAtMost l (fun t => pack (P t)) d := by
  have ha : ∀ i, Scalar C (fun y => pack (A y) i) := fun _ => hA _ _
  obtain ⟨b,hb⟩ := dependent_of_sdim_image ha hT
  let U := {t | P t ∈ A '' (T : Set C.X)}
  refine ⟨U, hm, b, hb _ ?_⟩
  rintro _ ⟨⟨t,y,hy,he⟩,rfl⟩
  exact ⟨y,hy,congrArg pack he⟩

end
end ZilberPink.Coordinates.HorizontalDimension
