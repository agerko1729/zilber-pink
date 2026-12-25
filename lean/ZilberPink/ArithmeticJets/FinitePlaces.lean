import ZilberPink.CauchyGateArithmetic
import ZilberPink.ArithmeticJets.Radius
import ZilberPink.ArithmeticJets.Heights

/-!
# Bounds for a Cauchy gate at one finite place

The bound on frame coefficients has a fixed factor and an exponential
factor. Both may vary with the place. All sums use the ultrametric
inequality, so no factor depends on the size of the register.
-/

namespace ZilberPink.CauchyGate
open NumberField FrameTaylor RiemannCover ArithmeticFrame OrbitDescent.Jet
noncomputable section
variable {L : FieldOfConstants} [NumberField L] {w : FinitePlace L}
    {a b : ℝ} {x y : ℂ} {I J K : Type}

private def Entry (w : FinitePlace L) (a : ℝ) (x : ℂ) : Prop :=
  ∃ u : L, (u:ℂ) = x ∧ w u ≤ a

namespace Entry

private theorem mono (h : Entry w a x) (k : a ≤ b) : Entry w b x :=
  let ⟨u,e,hu⟩ := h; ⟨u,e,hu.trans k⟩

private theorem nat (n : ℕ) : Entry w 1 n :=
  ⟨n,by simp,(show IsNonarchimedean w.val from w.add_le).apply_natCast_le_one⟩

private theorem zero (h : 0 ≤ a) : Entry w a 0 := ⟨0,rfl,by simpa using h⟩

private theorem add (h : Entry w a x) (k : Entry w a y) : Entry w a (x+y) := by
  obtain ⟨u,rfl,hu⟩ := h
  obtain ⟨v,rfl,hv⟩ := k
  exact ⟨u+v,rfl,(w.add_le u v).trans (max_le hu hv)⟩

private theorem sub (h : Entry w a x) (k : Entry w a y) : Entry w a (x-y) := by
  obtain ⟨v,rfl,hv⟩ := k
  rw [sub_eq_add_neg]
  exact h.add ⟨-v,rfl,by simpa using hv⟩

private theorem mul (h : Entry w a x) (k : Entry w b y) : Entry w (a*b) (x*y) := by
  obtain ⟨u,rfl,hu⟩ := h
  obtain ⟨v,rfl,hv⟩ := k
  exact ⟨u*v,rfl,by rw [map_mul]; exact mul_le_mul hu hv (w.val.nonneg _) ((w.val.nonneg _).trans hu)⟩

private theorem pow (h : Entry w a x) (n : ℕ) : Entry w (a^n) (x^n) := by
  obtain ⟨u,rfl,hu⟩ := h
  exact ⟨u^n,by simp,by rw [map_pow]; exact pow_le_pow_left₀ (w.val.nonneg _) hu _⟩

private theorem sum (ha : 0 ≤ a) {f : I → ℂ} (s : Finset I)
    (h : ∀ i ∈ s, Entry w a (f i)) : Entry w a (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact zero ha
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Entry

private structure MatrixBound (w : FinitePlace L) (a : ℝ) (A : Matrix I J ℂ) : Prop where
  one_le : 1 ≤ a
  entry : ∀ i j, Entry w a (A i j)

namespace MatrixBound
variable {A : Matrix I J ℂ}

private theorem mono (h : MatrixBound w a A) (k : a ≤ b) : MatrixBound w b A :=
  ⟨h.one_le.trans k,fun i j => (h.entry i j).mono k⟩

private theorem mul [Fintype J] {B : Matrix J K ℂ} (h : MatrixBound w a A) (k : MatrixBound w b B) :
    MatrixBound w (a*b) (A*B) := by
  have hp := one_le_mul_of_one_le_of_one_le h.one_le k.one_le
  exact ⟨hp,fun i j => Entry.sum (zero_le_one.trans hp) _ fun t _ => (h.entry i t).mul (k.entry t j)⟩

private theorem perm [DecidableEq I] (e : Equiv.Perm I) : MatrixBound w 1 (e.permMatrix ℂ) := by
  refine ⟨le_rfl,fun i j => ?_⟩
  change Entry w 1 (if _ then 1 else 0)
  split
  · simpa using Entry.nat (w:=w) 1
  exact Entry.zero zero_le_one

private theorem one [DecidableEq I] : MatrixBound w 1 (1 : Matrix I I ℂ) := by
  simpa using perm (w:=w) (1 : Equiv.Perm I)

private theorem blocks {A B C D : Matrix I I ℂ} (h : MatrixBound w a A) (i : MatrixBound w a B)
    (j : MatrixBound w a C) (k : MatrixBound w a D) : MatrixBound w a (Matrix.fromBlocks A B C D) := by
  refine ⟨h.one_le,?_⟩
  rintro (m|m) (n|n)
  · exact h.entry m n
  · exact i.entry m n
  · exact j.entry m n
  · exact k.entry m n

private theorem sub {B : Matrix I J ℂ} (h : MatrixBound w a A) (k : MatrixBound w a B) :
    MatrixBound w a (A-B) := ⟨h.one_le,fun i j => (h.entry i j).sub (k.entry i j)⟩

private theorem doubled [Fintype I] [DecidableEq I] {A B : Matrix I I ℂ}
    (h : MatrixBound w a A) (k : MatrixBound w a B) :
    MatrixBound w (a^3) (gate A B) ∧ MatrixBound w (a^3) (gate A B)⁻¹ := by
  have h₁ : a ≤ a^3 := by simpa using pow_le_pow_right₀ h.one_le (by decide : 1 ≤ 3)
  have h₂ : a*a ≤ a^3 := by rw [←pow_two]; exact pow_le_pow_right₀ h.one_le (by decide)
  have hu : MatrixBound w (a^3) (1 : Matrix I I ℂ) := one.mono (h.one_le.trans h₁)
  have hv : MatrixBound w a (A+A) := ⟨h.one_le,fun i j => (h.entry i j).add (h.entry i j)⟩
  have h11 := (hv.mono h₁).sub (((h.mul k).mul h).mono (by rw [pow_succ,pow_two]))
  have h12 := ((h.mul k).mono h₂).sub hu
  have h21 := hu.sub ((k.mul h).mono h₂)
  have h22 := k.mono h₁
  rw [inv_gate]
  exact ⟨blocks h11 h12 h21 h22,blocks h22 h21 h12 h11⟩

private theorem place {V : Matrix I J L} (h : MatrixBound w a A) (he : V.map (algebraMap L ℂ) = A)
    (i : I) (j : J) : w (V i j) ≤ a := by
  obtain ⟨v,hv,hb⟩ := h.entry i j
  rw [show V i j = v from Subtype.ext ((congrFun (congrFun he i) j).trans hv.symm)]
  exact hb

end MatrixBound

variable {P T : Finset ℂ} {n : ℕ} {M : Model P n} {G : Type} [Group G] [Finite G]
    {D : Deck M G} {h : M.IsArithmetic} (A : Frame D h) (w : FinitePlace L) {B R : ℝ}
    (hB : 1 ≤ B) (hR : 1 ≤ R)
    (hA : ∀ x : M.Ω, (M.π x).val ∈ T → ∀ i j, ∃ u : L,
      (u:ℂ) = coeff (along M x (A.coefficient i)) j ∧ w u ≤ B*R^j)
    (hT : ∀ t ∈ T, ∃ u : L, (u:ℂ) = t ∧ w u ≤ R)
    [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)

include hB hR hA in
private theorem series_bound (x : M.Ω) (hx : (M.π x).val ∈ T) (b : Bool) (d : ℕ) :
    MatrixBound w (B*R^d) (series (A.jet ρ x b) d) := by
  letI := Fintype.ofFinite G
  have hp : 1 ≤ B*R^d := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hR)
  refine ⟨hp,fun i j => ?_⟩
  unfold series
  split
  · rw [A.jet_sum]
    refine Entry.sum (zero_le_one.trans hp) _ fun g _ => ?_
    let k := i.1.val-j.1.val
    have hk : k ≤ d := (Nat.sub_le ..).trans i.1.isLt.le
    have hf : Entry w (B*R^k) _ := hA x hx (b,g) k
    have hg := ((MatrixBound.perm (w:=w) (ρ g)⁻¹).entry i.2 j.2).mul hf
    rw [one_mul] at hg
    exact hg.mono (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR hk) (zero_le_one.trans hB))
  exact Entry.zero (zero_le_one.trans hp)

omit [Fintype I] in
include hR in
private theorem shift_bound {p q : ℂ} (hp : Entry w R p) (hq : Entry w R q) (d l : ℕ) :
    MatrixBound w (R^d) (shift I p q d l) := by
  refine ⟨one_le_pow₀ hR,fun i j => ?_⟩
  unfold shift
  split
  · have hg := (Entry.nat (j.1.val.choose i.1.val)).mul ((hq.sub hp).pow (j.1.val-i.1.val))
    rw [one_mul] at hg
    exact hg.mono (pow_le_pow_right₀ hR ((Nat.sub_le ..).trans j.1.isLt.le))
  exact Entry.zero (pow_nonneg (zero_le_one.trans hR) _)

include hB hR hA hT in
private theorem product_bound (d l : ℕ) (s : List (Step M I)) (hs : ∀ a ∈ s, a.centers T) :
    MatrixBound w ((B^2*R^(2*(d+l)))^s.length) (product A ρ d l s) := by
  have hu : 1 ≤ B^2*R^(2*(d+l)) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) (one_le_pow₀ hR)
  induction s with
  | nil => simpa only [List.length_nil,pow_zero,product,List.map_nil,List.prod_nil] using MatrixBound.one
  | cons t s ih =>
    have ht : MatrixBound w (B^2*R^(2*(d+l))) (Step.actual A ρ d l t) := by
      have hc := hs t (List.mem_cons_self ..)
      rcases t with e|⟨x,y,γ⟩
      · exact (MatrixBound.perm _).mono hu
      have hp := hT _ hc.1
      have hq := hT _ hc.2
      have hx := series_bound A w hB hR hA ρ x hc.1 false d
      have hy := series_bound A w hB hR hA ρ y hc.2 true l
      have e : B^2*R^(2*(d+l)) = R^l*(B*R^l)*R^d*(B*R^d) := by
        rw [show 2*(d+l) = l+l+d+d by omega,pow_add,pow_add,pow_add]
        ring
      rw [e]
      exact (((shift_bound (I:=I) w hR hq hp l d).mul hy).mul (shift_bound w hR hp hq d l)).mul hx
    rw [List.length_cons,pow_succ']
    exact ht.mul (ih fun a ha => hs a (List.mem_cons_of_mem _ ha))

include hB hR hA hT in
/-- A field-valued lift and its inverse satisfy the same entrywise bound. -/
theorem gate_place_slope (s t : List (Step M I))
    (hs : ∀ a ∈ s, a.centers T) (ht : ∀ a ∈ t, a.centers T)
    (k : ℕ) (hsk : s.length ≤ k) (htk : t.length ≤ k) (d l : ℕ)
    (V : Matrix (Modes I d ⊕ Modes I d) (Modes I d ⊕ Modes I d) L)
    (hv : V.map (algebraMap L ℂ) = gate (product A ρ d l s) (product A ρ d l t))
    (hi : (V⁻¹).map (algebraMap L ℂ) = (gate (product A ρ d l s) (product A ρ d l t))⁻¹) :
    ∀ i j, w (V i j) ≤ B^(6*k)*R^(6*(d+l)*k) ∧ w (V⁻¹ i j) ≤ B^(6*k)*R^(6*(d+l)*k) := by
  have hu : 1 ≤ B^2*R^(2*(d+l)) := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hB) (one_le_pow₀ hR)
  have ha := (product_bound A w hB hR hA hT ρ d l s hs).mono (pow_le_pow_right₀ hu hsk)
  have hb := (product_bound A w hB hR hA hT ρ d l t ht).mono (pow_le_pow_right₀ hu htk)
  have H := ha.doubled hb
  have he : ((B^2*R^(2*(d+l)))^k)^3 = B^(6*k)*R^(6*(d+l)*k) := by
    rw [← pow_mul,mul_pow,← pow_mul,← pow_mul,show 2*(k*3)=6*k by ring,
      show 2*(d+l)*(k*3)=6*(d+l)*k by ring]
  rw [he] at H
  exact fun i j => ⟨H.1.place hv i j,H.2.place hi i j⟩

end
end ZilberPink.CauchyGate

namespace ZilberPink.CauchyGate
open RiemannCover FrameTaylor NumberField ArithmeticFrame OrbitDescent.Jet
noncomputable section

variable {P T : Finset ℂ} {n : ℕ} {M : Model P n} {G : Type} [Group G] [Finite G]
  {D : Deck M G} {h : M.IsArithmetic} {L : FieldOfConstants} [NumberField L] {Q N : ℕ}

/-- The original Taylor denominator controls the exceptional places.
The new slope comes from the radius estimate and the distances from
the centers to the punctures. -/
theorem finite_offset (A : Frame D h) (p t : Finset L)
    (hP : ∀ z ∈ P, ∃ y ∈ p, (y:ℂ) = z) (hT : ∀ z ∈ T, ∃ y ∈ t, (y:ℂ) = z)
    (hQ : 0 < Q)
    (hr : ∀ v : AbsoluteValue L ℝ, IsNonarchimedean v → ∀ z ∈ T, ∀ a : ℝ, 0 < a →
      (∀ u ∈ P, ∃ c : L, (c:ℂ) = u-z ∧ a ≤ v c) →
      ∀ x : M.Ω, (M.π x).val = z → ∀ f, JetBound.Defined L M z f →
        PowerSeries.HasGaussNorm v (a * v (Q:L)) (JetBound.value L M x f))
    (hN : 0 < N)
    (hA : ∀ x : M.Ω, (M.π x).val ∈ T → ∀ i, IntegralAt L N (along M x (A.coefficient i))) :
    ∃ b : FinitePlace L → ℝ, (∀ w, 1 ≤ b w) ∧ Function.HasFiniteMulSupport b ∧
      ∀ w : FinitePlace L, let R := scale (factors p t) w * (w (Q:L))⁻¹
        1 ≤ R ∧
        (∀ x : M.Ω, (M.π x).val ∈ T → ∀ i j, ∃ u : L,
          (u:ℂ) = coeff (along M x (A.coefficient i)) j ∧ w u ≤ b w * R^j) ∧
        (∀ z ∈ T, ∃ u : L, (u:ℂ) = z ∧ w u ≤ R) := by
  classical
  let Z (w : FinitePlace L) := scale (factors p t) w
  let R (w : FinitePlace L) := Z w * (w (Q:L))⁻¹
  have hZ (w : FinitePlace L) : 1 ≤ Z w := scale_one_le ..
  have hZR (w : FinitePlace L) : Z w ≤ R w := by
    have hq : 0 < w (Q:L) := FinitePlace.pos_iff.mpr (Nat.cast_ne_zero.mpr hQ.ne')
    exact le_mul_of_one_le_right (zero_le_one.trans (hZ w))
      ((one_le_inv₀ hq).mpr (Jets.nat_le_one w.add_le Q))
  have hR (w : FinitePlace L) : 1 ≤ R w := (hZ w).trans (hZR w)
  have hd (z : ℂ) (hz : z ∈ T) i : JetBound.Defined L M z (A.coefficient i) :=
    JetBound.Defined.of_coeff (A.coefficient_regular i) fun x hx j =>
      (hA x (hx.symm ▸ hz) i).field hN j
  let X := {x : M.Ω | (M.π x).val ∈ T}
  have hX : X.Finite := by
    have ht : (Subtype.val ⁻¹' (T : Set ℂ) : Set (PathCover.punctured P)).Finite :=
      T.finite_toSet.preimage Subtype.val_injective.injOn
    exact ht.preimage' (fun t _ => (M.S.size t).1)
  haveI := hX.to_subtype
  let F (x : X) (i : Bool × G) := JetBound.value L M x.val (A.coefficient i)
  have hg (w : FinitePlace L) (x : X) (i : Bool × G) :
      PowerSeries.HasGaussNorm w.val (R w)⁻¹ (F x i) := by
    let z := (M.π x.val).val
    have hz : z ∈ T := x.property
    have hpos := zero_lt_one.trans_le (hZ w)
    have hp : ∀ u ∈ P, ∃ c : L, (c:ℂ) = u-z ∧ (Z w)⁻¹ ≤ w c := by
      intro u hu
      obtain ⟨b,hb,eb⟩ := hP u hu
      obtain ⟨y,hy,ey⟩ := hT z hz
      have hne : b ≠ y := by
        rintro rfl
        exact (show z ∉ P from (M.π x.val).property) ((eb.symm.trans ey) ▸ hu)
      refine ⟨b-y,by simp [eb,ey],?_⟩
      apply (inv_le_comm₀ hpos (FinitePlace.pos_iff.mpr (sub_ne_zero.mpr hne))).mpr
      rw [← map_inv₀]
      exact le_scale _ _ (difference_mem hb hy)
    rw [show (R w)⁻¹ = (Z w)⁻¹ * w (Q:L) by simp only [R,mul_inv,inv_inv]]
    exact hr w.val w.add_le z hz _ (inv_pos.mpr hpos) hp x.val rfl _ (hd z hz i)
  have ho (w : FinitePlace L) : ∃ B : ℝ, 1 ≤ B ∧ (w (N:L) = 1 → B = 1) ∧
      ∀ x : M.Ω, (M.π x).val ∈ T → ∀ i j, ∃ u : L,
        (u:ℂ) = coeff (along M x (A.coefficient i)) j ∧ w u ≤ B * R w ^ j := by
    by_cases hw : w (N:L) = 1
    · refine ⟨1,le_rfl,fun _ => rfl,fun x hx i j => ?_⟩
      obtain ⟨u,he,hu⟩ := Clears.places (hA x hx i j) hN
      have hh : w u ≤ 1 := by simpa [hw] using hu w
      exact ⟨u,he,by simpa using hh.trans (one_le_pow₀ (hR w) (n := j))⟩
    let V (s : X × (Bool × G)) := PowerSeries.gaussNorm w.val (R w)⁻¹ (F s.1 s.2)
    obtain ⟨B,hB⟩ := (Set.finite_range V).bddAbove
    refine ⟨max B 1,le_max_right ..,fun h => (hw h).elim,fun x hx i j => ?_⟩
    let y : X := ⟨x,hx⟩
    refine ⟨PowerSeries.coeff j (F y i),(hd _ hx i).value_coeff rfl j,?_⟩
    apply (div_le_iff₀ (pow_pos (zero_lt_one.trans_le (hR w)) _)).mp
    rw [div_eq_mul_inv,← inv_pow]
    exact (Jets.weight_le (hg w y i) j).trans ((hB ⟨(y,i),rfl⟩).trans (le_max_left ..))
  choose b hb hu ha using ho
  refine ⟨b,hb,(finite_exceptions L N hN).subset (fun w hw he => hw (hu w he)),
    fun w => ⟨hR w,ha w,fun z hz => ?_⟩⟩
  obtain ⟨y,hy,he⟩ := hT z hz
  exact ⟨y,he,(le_scale _ _ (center_mem hy)).trans (hZR w)⟩

end
end ZilberPink.CauchyGate
