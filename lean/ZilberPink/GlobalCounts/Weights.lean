import ZilberPink.GlobalCounts.Members
import ZilberPink.Isolation.Projections
import ZilberPink.GlobalCounts.Degree
import ZilberPink.GlobalCounts.Theorem

/-!
# Global estimates for the sum of geometric degrees

For each dimension choose one complementary linear section that works
for all the relatively special members of the input. Every intersection
point is usable. Counting distinct optimal points on the finitely many
components of the sections thus counts each subvariety with its degree.
The estimate is still subject to a Hodge complexity cutoff.
-/

namespace ZilberPink.Coordinates.LinearDegree
open Set RankSections HorizontalDimension RationalAdvance
open private samples from ZilberPink.GlobalCounts.Degree
noncomputable section
variable {B : ModelObj} {r : ℕ} (V : Variation B.M r)
local notation "Var" => Subvariety B.X

/-- Replace each member by as many copies as its geometric degree. -/
private def copies (B : ModelObj) (O : Set (Subvariety B.X)) : Set (Subvariety B.X × ℕ) :=
  {p | p.1 ∈ O ∧ p.2 < degree B p.1}

open private exists_planes from ZilberPink.GlobalCounts.Hyperplanes

/-- For each dimension, one common linear section simultaneously realizes
every generic cardinality and avoids all unwanted rank drops. -/
private theorem common (Y : Var) (m : ℕ) :
    ∃ F : Set Var, F.Finite ∧
      ∀ W ∈ relative V Y, sdim W = m → ∃ f : Fin (degree B W) → B.X, Function.Injective f ∧
        ∀ i, ∃ T ∈ F, Section V Y W T (f i) := by
  classical
  letI := B.M.noetherian
  let A := {W ∈ relative V Y | sdim W = m}
  let K := relative V Y ∪ V.data.special
  let H := insert Y (K ∪ ⋃ W ∈ A, ⋃ Z ∈ K, maximalMembers (inside ((W : Set B.X) ∩ Z)))
  have ha : A.Countable := (countable_relative V Y).mono fun _ hw => hw.1
  have hk : K.Countable := (countable_relative V Y).union
    (V.countable_special_smooth B.smooth (V.closedTransported B.smooth))
  have hh : H.Countable := (hk.union (ha.biUnion fun W _ => hk.biUnion fun Z _ =>
    (finite_maximalMembers_inside (W.isClosed.inter Z.isClosed)).countable)).insert _
  have hg (W : A) : ∃ p : Pol m B.n, p ≠ 0 ∧ ∀ v, MvPolynomial.eval v p ≠ 0 →
      let S := (W.val : Set B.X) ∩ planes B v
      S.Finite ∧ S.ncard = degree B W.val := by
    have h := (degree_spec B W.val).1
    unfold HasDegree at h
    rw [W.property.2,Int.toNat_natCast] at h
    exact h
  letI := ha.to_subtype
  choose g hn hg using hg
  obtain ⟨v,hv,hcut,_⟩ := exists_planes B m hh (countable_range g)
    (by rintro _ ⟨W,rfl⟩; exact hn W)
  let F := maximalMembers (inside ((Y : Set B.X) ∩ planes B v))
  have hc := Y.isClosed.inter hcut.1
  refine ⟨F,finite_maximalMembers_inside hc,?_⟩
  intro W hw hm
  let w : A := ⟨W,hw,hm⟩
  obtain ⟨hs,he⟩ := hg w v (hv _ (mem_range_self w))
  have hx : ∃ f : Fin (degree B W) → B.X, Function.Injective f ∧
      ∀ i, f i ∈ (W : Set B.X) ∩ planes B v := by
    change ((W : Set B.X) ∩ planes B v).ncard = degree B W at he
    rw [← he]
    exact samples hs
  obtain ⟨f,hi,hf⟩ := hx
  refine ⟨f,hi,fun i => ?_⟩
  let x := f i
  obtain ⟨hx,hv⟩ := hf i
  obtain ⟨R,hr,hrv,hxr,hd⟩ := hcut.2.2 Y x (hw.1 hx) hv
  obtain ⟨T,ht,hrt⟩ := exists_maximal_inside hc (show R ∈ inside _ from subset_inter hr hrv)
  have hty : T ≤ Y := ht.1.trans inter_subset_left
  have htv := ht.1.trans inter_subset_right
  have hd' := (sdim_strictMono B.smooth.1).monotone hrt
  have hd'' := hcut.2.1 Y (mem_insert _ _) T hty htv
  have hmin (Z : Var) (hz : Z ∈ K) (hxz : x ∈ (Z : Set B.X)) : W ≤ Z := by
    obtain ⟨U,hu,hxu⟩ := exists_maximal_inside (W.isClosed.inter Z.isClosed)
      (show point x ∈ inside _ from singleton_subset_iff.mpr ⟨hx,hxz⟩)
    have huH : U ∈ H := mem_insert_of_mem _ (Or.inr
      (mem_iUnion₂.mpr ⟨W,w.property,mem_iUnion₂.mpr ⟨Z,hz,hu⟩⟩))
    have hb := hcut.2.1 U huH (point x) hxu (singleton_subset_iff.mpr hv)
    rw [B.point_dim,zero_add,← hm] at hb
    have he := (show U ≤ W from hu.1.trans inter_subset_left).eq_or_lt.resolve_right
      (fun h => (sdim_strictMono B.smooth.1 h).not_ge hb)
    exact he ▸ hu.1.trans inter_subset_right
  refine ⟨T,ht,hw,⟨hty,hrt hxr,hx,by omega,?_⟩,fun Z hz => hmin Z (Or.inl hz),
    fun Z hz => hmin Z (Or.inr hz)⟩
  intro Z hz Q hqt hqz _
  rw [hm]
  exact hcut.2.1 Z (mem_insert_of_mem _ (Or.inl (Or.inl hz))) Q hqz (Subset.trans hqt htv)

private theorem indexed_cover {X T I : Type} {A : Set X} {L : X → ℕ}
    {F : Set I} (hF : F.Finite) (U : I → Set T) (d : I → T → ℕ)
    (hU : ∀ i ∈ F, SubpowerCount (U i) (d i)) {f : X → T} (hi : InjOn f A)
    (h : ∀ x ∈ A, ∃ i ∈ F, f x ∈ U i ∧ d i (f x) ≤ L x) :
    SubpowerCount A L := by
  let C i := {x ∈ A | f x ∈ U i ∧ d i (f x) ≤ L x}
  have hc (i) (hi' : i ∈ F) : SubpowerCount (C i) L := by
    refine SubpowerCount.of_finite_cover (finite_singleton i) (fun _ => U i) (d i)
      (fun _ _ => hU i hi') (hi.mono (fun _ hx => hx.1)) ?_
    exact fun x hx => ⟨i, mem_singleton i, hx.2⟩
  refine SubpowerCount.of_finite_cover hF C L hc Function.injective_id.injOn ?_
  intro x hx
  obtain ⟨i, hi', hd⟩ := h x hx
  exact ⟨i, hi', ⟨hx, hd⟩, le_rfl⟩

private theorem one_dimension (Y : Var) (m : ℕ) :
    SubpowerCount (copies B {W ∈ optima V.data.e (inside (Y : Set B.X)) | sdim W = m})
      (GradingProjector.memberCost V (Y : Set B.X) ∘ Prod.fst) := by
  classical
  let A := {W ∈ optima V.data.e (inside (Y : Set B.X)) | sdim W = m}
  obtain ⟨F,hF,hF'⟩ := common V Y m
  have hex (W : Var) : ∃ f : ℕ → B.X, W ∈ A →
      InjOn f (Iio (degree B W)) ∧ ∀ i < degree B W, ∃ T ∈ F, Section V Y W T (f i) := by
    let u := Classical.arbitrary B.X
    by_cases hw : W ∈ A
    swap
    · exact ⟨fun _ => u,fun h => (hw h).elim⟩
    obtain ⟨f,hi,hs⟩ := hF' W (relative_of_optimal hw.1) hw.2
    let g (i : ℕ) := if h : i < degree B W then f ⟨i,h⟩ else u
    have he (i : ℕ) (h : i < degree B W) : g i = f ⟨i,h⟩ := dif_pos h
    refine ⟨g,fun _ => ⟨?_,fun i h => (he i h).symm ▸ hs ⟨i,h⟩⟩⟩
    intro i hi' j hj' h
    rw [he i hi',he j hj'] at h
    exact congrArg Fin.val (hi h)
  choose f hf using hex
  have hi : InjOn (fun w : Var × ℕ => f w.1 w.2) (copies B A) := by
    rintro ⟨W,i⟩ ⟨hw,hi⟩ ⟨Z,j⟩ ⟨hz,hj⟩ he
    change f W i = f Z j at he
    obtain ⟨_,_,hW⟩ := (hf W hw).2 i hi
    obtain ⟨_,_,hZ⟩ := (hf Z hz).2 j hj
    have he' : W = Z := le_antisymm (hW.minimal Z hZ.member (he.symm ▸ hZ.cut.mem_member))
      (hZ.minimal W hW.member (he ▸ hW.cut.mem_member))
    subst Z
    exact Prod.ext rfl ((hf W hw).1 hi hj he)
  apply indexed_cover hF (optimalPoints V) (GradingProjector.separationCost V)
    (fun T _ => subpower_separation V T) hi
  rintro ⟨W,i⟩ ⟨hw,hi⟩
  obtain ⟨T,ht,h⟩ := (hf W hw).2 i hi
  exact ⟨T,ht,h.optimal hw.1,((GradingProjector.memberCost_spec hw.1).section_bound h).cost⟩

private theorem irreducible_count (Y : Var) :
    SubpowerCount (copies B (optima V.data.e (inside (Y : Set B.X)))) (GradingProjector.memberCost V (Y : Set B.X) ∘ Prod.fst) := by
  refine SubpowerCount.of_finite_cover (finite_Iic (sdim Y).toNat) _ _
    (fun m _ => one_dimension V Y m) Function.injective_id.injOn ?_
  rintro ⟨W,i⟩ ⟨hw,hi⟩
  have hd := (sdim_strictMono B.smooth.1).monotone (show W ≤ Y from hw.1)
  have hm : sdim W = (sdim W).toNat := (Int.toNat_of_nonneg (Int.natCast_nonneg _)).symm
  exact ⟨(sdim W).toNat,Int.toNat_le_toNat hd,⟨⟨hw,hm⟩,hi⟩,le_rfl⟩

private theorem lifted_gap {D : Set B.X} (hD : IsClosed D) :
    SubpowerCount (copies B (optima V.data.e (inside D))) (GradingProjector.memberCost V D ∘ Prod.fst) := by
  letI := B.M.noetherian
  refine indexed_cover (finite_maximalMembers_inside hD) _ _
    (fun Y _ => irreducible_count V Y) Function.injective_id.injOn ?_
  rintro ⟨W,i⟩ ⟨hw,hi⟩
  obtain ⟨Y,hy,hle⟩ := exists_maximal_inside hD hw.1
  exact ⟨Y,hy,⟨⟨hle,fun T ht hl => hw.2 T (Subset.trans ht hy.1) hl⟩,hi⟩,
    ((GradingProjector.memberCost_spec hw).subset hy.1).cost⟩

private theorem lifted_optima {D : Set B.X} (hD : IsClosed D) :
    SubpowerCount (copies B (optima V.data.e (inside D))) (lieDenominator V ∘ Prod.fst) := by
  refine SubpowerCount.of_finite_cover (finite_singleton ()) (fun _ => copies B (optima V.data.e (inside D)))
    (GradingProjector.memberCost V D ∘ Prod.fst) (fun _ _ => lifted_gap V hD) Function.injective_id.injOn ?_
  exact fun w hw => ⟨(), mem_singleton (), hw, (GradingProjector.member_lie hw.1).cost⟩

open private RankSections.optimal_input from ZilberPink.Isolation.Atypical
open private OrbitLoss.atypical_families from ZilberPink.Isolation.Projections

private theorem lifted_atypical {z : B.X} {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel B.smooth z Γ)
    (hp : IsProperMap (V.hodgePeriodMap hg B.smooth)) :
    SubpowerCount (copies B (maximalMembers (BKU.atypical V hg))) (lieDenominator V ∘ Prod.fst) := by
  letI := B.M.noetherian
  rw [OrbitLoss.atypical_families hg hl hp]
  have h := V.domainGeometry B.smooth hg hl
  let D := V.chosenPeriodMap hg ⁻¹' V.hodgeSingular hg
  have hF : (inputs (B := B) D).Finite := (finite_maximalMembers_inside h.2.1).insert _
  refine SubpowerCount.of_finite_cover hF _ _
    (fun Y _ => lifted_optima V Y.isClosed) Function.injective_id.injOn ?_
  rintro ⟨W,i⟩ ⟨hw,hi⟩
  obtain ⟨Y,hY,ho,_⟩ := RankSections.optimal_input V h.2.1 h.2.2 hw
  exact ⟨Y,hY,⟨ho,hi⟩,le_rfl⟩

/-- The bounded family must be finite, and the sum of its geometric
degrees must satisfy the bound for each positive exponent. -/
def DegreeCount (B : ModelObj) (O : Set (Subvariety B.X)) (L : Subvariety B.X → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ H : ℝ, 1 ≤ H →
    let S := {W ∈ O | (L W : ℝ) ≤ H}
    ∃ h : S.Finite, ((h.toFinset.sum (degree B) : ℕ) : ℝ) ≤ C * H^ε

private theorem sum_of_copies {O : Set Var} {L : Var → ℕ}
    (h : SubpowerCount (copies B O) (L ∘ Prod.fst)) :
    DegreeCount B O L := by
  classical
  intro ε hε
  obtain ⟨C,hC,h⟩ := h ε hε
  refine ⟨C,hC,?_⟩
  intro H hH S
  let T := {z ∈ copies B O | (L z.1 : ℝ) ≤ H}
  obtain ⟨ht,hc⟩ := h H hH
  change T.Finite at ht
  change (T.ncard : ℝ) ≤ _ at hc
  have hs : S.Finite := (ht.image Prod.fst).subset fun W hW =>
    ⟨(W,0),⟨⟨hW.1,(degree_spec B W).2⟩,hW.2⟩,rfl⟩
  let F := hs.toFinset.sigma fun W => Finset.range (degree B W)
  let f : (Σ _ : Var, ℕ) → Var × ℕ := fun z => (z.1,z.2)
  have hi : Function.Injective f := by
    rintro ⟨W,i⟩ ⟨Z,j⟩ h
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    rfl
  have hm : MapsTo f (↑F) T := by
    rintro ⟨W,i⟩ hz
    obtain ⟨hw,hi⟩ := Finset.mem_sigma.mp hz
    obtain ⟨hO,hL⟩ := hs.mem_toFinset.mp hw
    exact ⟨⟨hO,Finset.mem_range.mp hi⟩,hL⟩
  have hb := ncard_le_ncard_of_injOn f hm hi.injOn ht
  rw [ncard_coe_finset] at hb
  simp only [F,Finset.card_sigma,Finset.card_range] at hb
  exact ⟨hs,le_trans (by exact_mod_cast hb) hc⟩

/-- Count optima by the cost of any witness that keeps their defect
below every larger competitor. No properness or simplicity is required. -/
theorem degree_separation {D : Set B.X} (hD : IsClosed D) :
    DegreeCount B (optima V.data.e (inside D)) (GradingProjector.memberCost V D) :=
  sum_of_copies (lifted_gap V hD)

/-- Sum of degrees of source optima up to a full Lie denominator. -/
theorem degree_optima {D : Set B.X} (hD : IsClosed D) :
    DegreeCount B (optima V.data.e (inside D)) (lieDenominator V) :=
  sum_of_copies (lifted_optima V hD)

/-- The bound also holds for the smaller family of period optima. -/
theorem degree_period_optima {D : Set B.X} (hD : IsClosed D) :
    DegreeCount B (optima V.data.δ (inside D)) (lieDenominator V) := by
  apply sum_of_copies
  exact (lifted_optima V hD).mono
    fun _ h => ⟨CodimensionTest.period_optima_subset V D h.1,h.2⟩

/-- At a domain level containing monodromy, count both clauses of
atypicality for the proper period map with degree weights. -/
theorem degree_maximal_atypical {z : B.X} {Γ : Subgroup (RationalChange r)}
    (hg : V.monodromyGroup z ≤ Γ) (hl : V.DomainLevel B.smooth z Γ)
    (hp : IsProperMap (V.hodgePeriodMap hg B.smooth)) :
    DegreeCount B (maximalMembers (BKU.atypical V hg)) (lieDenominator V) :=
  sum_of_copies (lifted_atypical V hg hl hp)

end
end ZilberPink.Coordinates.LinearDegree

/-! ## Other complexity bounds -/

namespace ZilberPink.Coordinates.LinearDegree
open Set RationalAdvance
noncomputable section

private theorem degree_change {B : ModelObj} {D : Subvariety B.X → ℕ} {T : Set (Subvariety B.X)}
    (h : DegreeCount B T D) (L : ℝ → Set (Subvariety B.X)) (a b : ℕ)
    (hL : ∀ H : ℝ, 1 ≤ H → ∀ x ∈ L H, x ∈ T ∧ (D x : ℝ) ≤ a * H^b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ H : ℝ, 1 ≤ H →
      ∃ hf : (L H).Finite, ((hf.toFinset.sum (degree B) : ℕ) : ℝ) ≤ c*H^ε := by
  let n := b+1
  have hn : (0 : ℝ) < n := by unfold n; positivity
  let A : ℝ := a+1
  have ha : 1 ≤ A := le_add_of_nonneg_left (Nat.cast_nonneg _)
  let η := ε/n
  obtain ⟨C,hC,h⟩ := h η (div_pos hε hn)
  refine ⟨C*A^η,by positivity,fun H hH => ?_⟩
  obtain ⟨hf,hb⟩ := h (A*H^n) (one_le_mul_of_one_le_of_one_le ha (one_le_pow₀ hH))
  have hs : L H ⊆ {x ∈ T | (D x : ℝ) ≤ A*H^n} := by
    intro x hx
    obtain ⟨ht,hu⟩ := hL H hH x hx
    exact ⟨ht,hu.trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
      (pow_le_pow_right₀ hH (Nat.le_succ _)) (by positivity) (by positivity))⟩
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast_mul (by positivity),
    show (n : ℝ) * η = ε by unfold η; field_simp, ← mul_assoc] at hb
  have hu := hf.subset hs
  have hh : hu.toFinset ⊆ hf.toFinset := by simpa using hs
  exact ⟨hu,(Nat.cast_le.mpr (Finset.sum_le_sum_of_subset hh)).trans hb⟩

variable {B : ModelObj} {r : ℕ} {V : Variation B.M r} {T : Set (Subvariety B.X)}

theorem DegreeCount.intrinsic (h : DegreeCount B T (lieDenominator V)) :
    DegreeCount B T V.intrinsicHeight := by
  obtain ⟨a,ha⟩ := lieDenominator_le_intrinsicHeight (B := B) V
  intro ε hε
  refine degree_change h (fun H => {x ∈ T | (V.intrinsicHeight x : ℝ) ≤ H}) a (9*(r*r)) ?_ hε
  rintro H hH x ⟨ht,hx⟩
  refine ⟨ht,?_⟩
  calc
    _ ≤ (a : ℝ) * (V.intrinsicHeight x : ℝ)^(9*(r*r)) := by exact_mod_cast ha x
    _ ≤ _ := by gcongr

theorem DegreeCount.discriminant (h : DegreeCount B T (lieDenominator V)) (ε : ℝ) (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ H : ℝ, 1 ≤ H →
      let U := T ∩ V.boundedDiscriminant ⌊H⌋₊
      ∃ hf : U.Finite, ((hf.toFinset.sum (degree B) : ℕ) : ℝ) ≤ c*H^ε := by
  obtain ⟨a,b,ha⟩ := V.intrinsicHeight_le_discriminant (M := B)
  refine degree_change h.intrinsic (fun H => T ∩ V.boundedDiscriminant ⌊H⌋₊) a b ?_ hε
  rintro H hH W ⟨ht,x,hx,hg,hb⟩
  have hx' : (V.endDiscriminant x : ℝ) ≤ H := (Nat.cast_le.mpr hb).trans (Nat.floor_le (zero_le_one.trans hH))
  refine ⟨ht,?_⟩
  calc
    _ ≤ (a : ℝ) * (V.endDiscriminant x : ℝ)^b := by exact_mod_cast (ha hx hg).2
    _ ≤ _ := by gcongr

end
end ZilberPink.Coordinates.LinearDegree
