import ZilberPink.CommonPole.Fixed

/-!
# A height gap between two modular invariants

The height comparison for a Hecke match uses only the two
invariants. Taking the larger degree bounds the cost of the
pair by a polynomial in one of their individual degrees.
-/

namespace ZilberPink.IncidenceCount

open Precision.LineApprox ConjugateCount Set
noncomputable section

/-- This is imposed only on the indicated algebraic pair. -/
def HeightGap (C : ℝ) (x y : ℂ) : Prop :=
  ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (s t : K), (s:ℂ) = x → (t:ℂ) = y →
    absoluteHeight s + absoluteHeight t ≤ C*(1+|absoluteHeight t - absoluteHeight s|)

private theorem absorb {C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ d h : ℝ, 1 ≤ d → 0 ≤ h →
      h ≤ C*(1+M*(1+Real.log d+Real.log (2+h))) → h ≤ A*d := by
  let c := 1+C*(1+M)
  have hc : 1 ≤ c := le_add_of_nonneg_right (by positivity)
  let b := 2*c
  have hb : 1 ≤ b := by unfold b;linarith
  let a := 1+c*Real.log b
  have ha : 0 ≤ a := by unfold a;have := Real.log_nonneg hb;positivity
  refine ⟨2*(c+a),by positivity,fun d h hd hh hv => ?_⟩
  have he := Real.log_le_sub_one_of_pos (show 0 < (2+h)/b by positivity)
  rw [Real.log_div (by positivity) (by positivity)] at he
  have he' : (Real.log (2+h) - Real.log b)*b ≤ 2+h :=
    (le_div_iff₀ (by positivity)).mp (he.trans (sub_le_self _ zero_le_one))
  have h₁ : c*Real.log (2+h) ≤ a+h/2 := by unfold b at he';unfold a;nlinarith only [he']
  have h₂ : 1+Real.log d ≤ d := by linarith [Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hd)]
  have h₃ := Real.log_nonneg (show 1 ≤ 2+h by linarith)
  have h₄ : h ≤ c*(d+Real.log (2+h)) := calc
    _ ≤ C*(1+M*(1+Real.log d+Real.log (2+h))) := hv
    _ ≤ C*(d+Real.log (2+h)+M*(d+Real.log (2+h))) := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact add_le_add (by linarith) (mul_le_mul_of_nonneg_left (add_le_add_left h₂ _) hM)
    _ = (C*(1+M))*(d+Real.log (2+h)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by linarith)
  nlinarith only [h₄,h₁,le_mul_of_one_le_right ha hd]

theorem height_of_field (K : IntermediateField ℚ ℂ) [NumberField K] (s : K) {x : ℂ}
    (hs : (s:ℂ) = x) {b : ℝ} (hb : absoluteHeight s ≤ b) : HeightAtMost (minpoly ℚ x) b := by
  subst x
  refine ⟨K,inferInstance,inferInstance,s,?_,hb⟩
  rw [Polynomial.IsRoot,Polynomial.eval_map,←Polynomial.aeval_def]
  exact K.val.injective ((Polynomial.aeval_algHom_apply K.val s _).symm.trans
    ((minpoly.aeval ℚ (s:ℂ)).trans (map_zero _).symm))

theorem HeightGap.field (C : ℝ) (hC : 0 ≤ C) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (s t : K),
      relatedJ s t → HeightGap C s t →
        absoluteHeight s + absoluteHeight t ≤ A*Module.finrank ℚ K := by
  obtain ⟨M,hM,hdiff⟩ := related_height_difference
  obtain ⟨A,hA,h⟩ := absorb hC hM
  refine ⟨A,hA,fun K _ s t hr hg => ?_⟩
  have he := hdiff K s t hr
  have hh : 0 ≤ absoluteHeight s + absoluteHeight t := by unfold absoluteHeight;positivity
  refine h _ _ (Nat.one_le_cast.mpr Module.finrank_pos) hh ((hg K s t rfl rfl).trans ?_)
  rw [←add_assoc 2]
  exact mul_le_mul_of_nonneg_left (add_le_add_right he 1) hC

theorem HeightGap.polyHeight (C : ℝ) (hC : 0 ≤ C) :
    ∃ A : ℝ, ∀ (x y : ℂ), IsAlgebraic ℚ x → IsAlgebraic ℚ y → relatedJ x y → HeightGap C x y →
      ConjugateCount.polyHeight A 2 x ∨ ConjugateCount.polyHeight A 2 y := by
  obtain ⟨A,hA,h⟩ := HeightGap.field C hC
  refine ⟨A,fun x y hx hy hr hg => ?_⟩
  let E := IntermediateField.adjoin ℚ {x}
  let F := IntermediateField.adjoin ℚ {y}
  have : FiniteDimensional ℚ E := IntermediateField.adjoin.finiteDimensional hx.isIntegral
  have : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional hy.isIntegral
  let K := E ⊔ F
  have : NumberField K := NumberField.of_module_finite ℚ K
  let s : K := ⟨x,(show E ≤ K from le_sup_left) (IntermediateField.subset_adjoin ℚ _ (mem_singleton _))⟩
  let t : K := ⟨y,(show F ≤ K from le_sup_right) (IntermediateField.subset_adjoin ℚ _ (mem_singleton _))⟩
  have hs : 0 ≤ absoluteHeight s := by unfold absoluteHeight;positivity
  have ht : 0 ≤ absoluteHeight t := by unfold absoluteHeight;positivity
  let d : ℝ := Module.finrank ℚ K
  have hv : absoluteHeight s + absoluteHeight t ≤ A*d := h K s t hr hg
  have hb : d ≤ (minpoly ℚ x).natDegree*(minpoly ℚ y).natDegree := by
    have hh := IntermediateField.finrank_sup_le E F
    rw [IntermediateField.adjoin.finrank hx.isIntegral,IntermediateField.adjoin.finrank hy.isIntegral] at hh
    unfold d
    exact_mod_cast hh
  rcases le_total (minpoly ℚ x).natDegree (minpoly ℚ y).natDegree with hl|hl
  · right
    refine ⟨hy,height_of_field K t rfl ((le_add_of_nonneg_left hs).trans (hv.trans ?_))⟩
    refine mul_le_mul_of_nonneg_left (hb.trans ?_) hA
    rw [pow_two]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hl) (Nat.cast_nonneg _)
  left
  refine ⟨hx,height_of_field K s rfl ((le_add_of_nonneg_right ht).trans (hv.trans ?_))⟩
  refine mul_le_mul_of_nonneg_left (hb.trans ?_) hA
  rw [pow_two]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hl) (Nat.cast_nonneg _)

end
end ZilberPink.IncidenceCount

/-!
# Matches on a full modular curve

A Hecke match on an arithmetic curve is an algebraic point
if the two coordinates are generically independent.
-/

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors DisjointCusp TriangleCusp AffineLine ConjugateCount ModelObj IncidenceCount
noncomputable section

variable {k : ℕ} {Y : Subvariety (power k).X}

abbrev invariant (x : (power k).X) := js (origin.slot line k) x

theorem invariant_act (σ : ArithmeticAut) (x : (power k).X) (i : Fin k) :
    invariant ((DisjointCusp.stable k).act σ x) i = σ (invariant x i) :=
  (congrArg jInvariant ((ordinary_parameters k).equivariant i σ x)).trans (map_jInvariant σ.toRingEquiv _).symm

theorem algebraic_of_match (hd : sdim Y ≤ 1)
    (ha : Chow.DefinedOverAlgebraics (power k).M.chow (Y : Set (power k).X))
    (hr : (TriangleCusp.joint k).V.data.a Y = k) {i j : Fin k} (hij : i ≠ j)
    {x : (power k).X} (hx : x ∈ (Y : Set (power k).X)) (hm : relatedJ (invariant x i) (invariant x j)) :
    ∀ l, IsAlgebraic ℚ (invariant x l) := by
  obtain ⟨N,hN,h⟩ := hm
  let C := (Y : Set (power k).X) ∩ {y | CM.Correspondence N (invariant y i) (invariant y j)}
  have hC : C.Finite := by
    apply (power k).M.finite_proper_curve hd (Y.isClosed.inter (closed_pair (origin.slot_regular line k) hN i j))
      inter_subset_left
    obtain ⟨b,hb,hfree⟩ := free_of_full hr
    exact fun hs => hfree.2 i j hij ((matched_iff b i j).mpr ⟨N,hN,(hs hb).2⟩)
  intro l
  apply algebraic_of_finite_orbit
  apply (hC.image (fun y => invariant y l)).subset
  rintro _ ⟨σ,rfl⟩
  refine ⟨(DisjointCusp.stable k).act σ x,⟨?_,?_⟩,invariant_act σ x l⟩
  · rw [←(DisjointCusp.stable k).image_eq_of_definedOverAlgebraics ha σ]
    exact mem_image_of_mem _ hx
  change CM.Correspondence _ _ _
  rw [invariant_act,invariant_act]
  exact h.map hN σ.toRingEquiv

def matchedLoss (Y : Subvariety (power k).X) (i j : Fin k) :=
  {x ∈ DisjointCusp.below (TriangleCusp.joint k).V Y | relatedJ (invariant x i) (invariant x j)}

end
end ZilberPink.Legendre.ModularValuation

/-!
# Arithmetic height tests for modular curves

The condition only concerns algebraic pairs, and permits a
finite exceptional set of pairs. For a disjoint match in four
coordinates either one of the two comparisons suffices.
-/

namespace ZilberPink.IncidenceCount.HeightGap

open Set
noncomputable section

def On (R : ℂ → ℂ → Prop) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ E : Set (ℂ × ℂ), E.Finite ∧
    ∀ x y, IsAlgebraic ℚ x → IsAlgebraic ℚ y → R x y → (x,y) ∉ E → HeightGap C x y

theorem On.mono {R S : ℂ → ℂ → Prop} (h : On R) (hs : ∀ x y, S x y → R x y) : On S := by
  obtain ⟨C,hC,E,hE,h⟩ := h
  exact ⟨C,hC,E,hE,fun x y hx hy he => h x y hx hy (hs x y he)⟩

theorem On.swap {R : ℂ → ℂ → Prop} (h : On R) : On (fun x y => R y x) := by
  obtain ⟨C,hC,E,hE,h⟩ := h
  refine ⟨C,hC,Prod.swap '' E,hE.image _,fun x y hx hy hr he K _ s t hs ht => ?_⟩
  have hh := h y x hy hx hr (fun e => he ⟨(y,x),e,rfl⟩) K t s ht hs
  rwa [add_comm,abs_sub_comm] at hh

end
end ZilberPink.IncidenceCount.HeightGap

namespace ZilberPink.Legendre.ModularValuation

open Set Coordinates Factors DisjointCusp TriangleCusp AffineLine ConjugateCount ModelObj IncidenceCount
noncomputable section
variable {k : ℕ} {Y : Subvariety (power k).X} {i j : Fin k}

def pairValues (Y : Subvariety (power k).X) (i j : Fin k) (x y : ℂ) : Prop :=
  ∃ b ∈ (Y : Set (power k).X), invariant b i = x ∧ invariant b j = y

theorem gap_of_relation {R : ℂ → ℂ → Prop} (hR : HeightGap.On R)
    (h : ∀ b ∈ (Y : Set (power k).X), R (invariant b i) (invariant b j)) :
    HeightGap.On (pairValues Y i j) :=
  hR.mono (by rintro _ _ ⟨b,hb,rfl,rfl⟩;exact h b hb)

theorem gap_swap (h : HeightGap.On (pairValues Y i j)) : HeightGap.On (pairValues Y j i) :=
  h.swap.mono (by rintro _ _ ⟨b,hb,hi,hj⟩;exact ⟨b,hb,hj,hi⟩)

theorem finite_invariant_fiber (hd : sdim Y ≤ 1) (hi : ¬ConstantSlot Y i) (v : ℂ) :
    {x ∈ (Y : Set (power k).X) | invariant x i = v}.Finite :=
  (power k).M.finite_proper_curve hd (Y.isClosed.inter (closed_js (origin.slot_regular line k) v))
    inter_subset_left (fun h => hi ⟨v,fun _ hx => (h hx).2⟩)

theorem finite_match_of_gap (hd : sdim Y ≤ 1)
    (ha : Chow.DefinedOverAlgebraics (power k).M.chow (Y : Set (power k).X))
    (hr : (TriangleCusp.joint k).V.data.a Y = k) (hij : i ≠ j)
    (hi : ¬ConstantSlot Y i) (hj : ¬ConstantSlot Y j) (hg : HeightGap.On (pairValues Y i j)) :
    (matchedLoss Y i j).Finite := by
  obtain ⟨C,hC,E,hE,h⟩ := hg
  obtain ⟨A,hA⟩ := HeightGap.polyHeight C hC
  have he := hE.biUnion (fun p _ => finite_invariant_fiber hd hi p.1)
  apply (he.union ((finite_invariant_below hd ha hi A 2).union (finite_invariant_below hd ha hj A 2))).subset
  rintro x ⟨hx,hm⟩
  by_cases ht : (invariant x i,invariant x j) ∈ E
  · exact .inl (mem_iUnion₂.mpr ⟨_,ht,hx.1,rfl⟩)
  have hv := algebraic_of_match hd ha hr hij hx.1 hm
  rcases hA _ _ (hv i) (hv j) hm (h _ _ (hv i) (hv j) ⟨x,hx.1,rfl,rfl⟩ ht) with h'|h'
  · exact .inr (.inl ⟨hx,h'⟩)
  exact .inr (.inr ⟨hx,h'⟩)

/-- A previously established finiteness result may replace the
height comparison for an individual pair. -/
def PairTest (Y : Subvariety (power k).X) (i j : Fin k) : Prop :=
  (matchedLoss Y i j).Finite ∨ HeightGap.On (pairValues Y i j)

theorem PairTest.finite (h : PairTest Y i j) (hd : sdim Y ≤ 1)
    (ha : Chow.DefinedOverAlgebraics (power k).M.chow (Y : Set (power k).X))
    (hr : (TriangleCusp.joint k).V.data.a Y = k) (hm : AllMoving Y) (hij : i ≠ j) :
    (matchedLoss Y i j).Finite :=
  h.elim id (finite_match_of_gap hd ha hr hij (hm i) (hm j))

theorem finite_pairs_of_test {Y : Subvariety (power 4).X} (hd : sdim Y ≤ 1)
    (ha : Chow.DefinedOverAlgebraics (power 4).M.chow (Y : Set (power 4).X))
    (hr : (TriangleCusp.joint 4).V.data.a Y = 4) (hm : AllMoving Y)
    (ht : PairTest Y 0 1 ∨ PairTest Y 2 3) : (coincidences Y).Finite := by
  have h (i j : Fin 4) (hij : i ≠ j) (hp : ∀ u : Vec 4, TwoPairs u → PeriodMatch (u i) (u j))
      (ht : PairTest Y i j) : (coincidences Y).Finite := by
    apply (ht.finite hd ha hr hm hij).subset
    rintro x ⟨hx,hu⟩
    refine ⟨⟨hx,?_⟩,(matched_iff x i j).mp (hp _ hu)⟩
    rw [Variation.source_defect_sdim,hr,rank_ordinary]
    have hh := hu.rank
    omega
  exact ht.elim (h 0 1 (by decide) fun _ h => h.1) (h 2 3 (by decide) fun _ h => h.2)

end
end ZilberPink.Legendre.ModularValuation
