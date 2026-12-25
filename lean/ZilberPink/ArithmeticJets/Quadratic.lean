import ZilberPink.ArithmeticJets.Gauss
import ZilberPink.ArithmeticJets.Regular
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Sylow

/-!
# Radius loss for anti-invariants

Assume all pairwise products of Hasse derivatives are bounded at a
positive radius. This holds for an odd function under a deck involution
when all invariant functions are bounded there and the algebra is
closed under differentiation. The function itself is then bounded at
that radius multiplied by the absolute value of four.
-/

namespace ZilberPink.Jets

open PowerSeries
noncomputable section

variable {K : Type*} [Field K] [CharZero K] {v : AbsoluteValue K ℝ} {a : ℝ} {f : PowerSeries K}

def boundedProducts (v : AbsoluteValue K ℝ) (a : ℝ) (f : PowerSeries K) : Prop :=
  ∀ i j : ℕ, HasGaussNorm v a (hasse i f * hasse j f)

omit [CharZero K] in
theorem four (v : AbsoluteValue K ℝ) : v (4 : K) = v (2 : K)^2 := by
  rw [← map_pow,show (2:K)^2 = 4 by ring]

private theorem scaled (hna : IsNonarchimedean v) (ha : 0 < a)
    (h : boundedProducts v a f) (hf0 : f ≠ 0) {j : ℕ} (hj : 0 < j) :
    (a * v (4:K))^j * size v a (hasse j f) ≤ v (2:K) * size v a f := by
  let b := a * v (4:K)
  have hd : 0 < v (2:K) := v.pos (by norm_num)
  have hc : 0 < v (4:K) := v.pos (by norm_num)
  have h4 : v (4:K) ≤ 1 := nat_le_one hna 4
  have hb : 0 < b := mul_pos ha hc
  have hff : HasGaussNorm v a (f*f) := by simpa only [hasse_zero] using h 0 0
  have hf := size_pos ha hff hf0
  change b^j * _ ≤ _
  induction j using Nat.strong_induction_on with
  | h j ih =>
    have hfj : HasGaussNorm v a (f * hasse j f) := by simpa only [hasse_zero] using h 0 j
    let A := (v (2:K) * size v a f)^2
    have hu : ∀ n, weight v a (hasse j (f*f)) n ≤ A / b^j := by
      intro n
      apply (le_div_iff₀ (pow_pos hb j)).mpr
      calc
        _ = (weight v a (hasse j (f*f)) n * a^j) * v (4:K)^j := by rw [show b = a * v (4:K) from rfl,mul_pow,mul_assoc]
        _ ≤ gaussNorm v a (f*f) * v (4:K) := by
          apply mul_le_mul (weight_hasse hna ha hff j n) _ (by positivity) (norm_nonneg ..)
          simpa using pow_le_pow_of_le_one hc.le h4 (show 1 ≤ j from hj)
        _ = _ := by unfold A; rw [four,mul_pow,size_sq,mul_comm]
    have hw : ∀ i ∈ interior j, ∀ n,
        weight v a (hasse i f * hasse (j-i) f) n ≤ A / b^j := by
      intro i hi n
      obtain ⟨hip,hil⟩ := interior_lt hi
      apply (weight_le (h i (j-i)) n).trans
      rw [cross hna ha (h i i) (h (j-i) (j-i)) (h i (j-i))]
      apply (le_div_iff₀ (pow_pos hb j)).mpr
      have e : b^j = b^i * b^(j-i) := by rw [← pow_add,Nat.add_sub_of_le hil.le]
      calc
        _ = (b^i * size v a (hasse i f)) * (b^(j-i) * size v a (hasse (j-i) f)) := by rw [e]; ring
        _ ≤ (v (2:K) * size v a f) * (v (2:K) * size v a f) :=
          mul_le_mul (ih i hil hip) (ih (j-i) (by omega) (by omega))
            (mul_nonneg (pow_nonneg hb.le _) (size_nonneg ..)) (mul_nonneg hd.le hf.le)
        _ = _ := (pow_two _).symm
    have H := norm_sub_sum_le hna ha.le hu hw
    rw [← isolate f hj,norm_mul hna ha (bounded_const _) hfj,gaussNorm_C v _ ha.le,
      cross hna ha hff (h j j) hfj] at H
    have H' := (le_div_iff₀ (pow_pos hb j)).mp H
    apply le_of_mul_le_mul_left _ (mul_pos hd hf)
    calc
      _ = v (2:K) * (size v a f * size v a (hasse j f)) * b^j := by ring
      _ ≤ A := H'
      _ = _ := pow_two _

/-- The estimate depends on the Gauss norm of the square. It allows
vanishing to arbitrary order at the expansion point. -/
theorem anti_weight (hna : IsNonarchimedean v) (ha : 0 < a)
    (h : boundedProducts v a f) (n : ℕ) :
    weight v (a * v (4 : K)) f n ≤ size v a f := by
  by_cases hf0 : f = 0
  · simpa only [weight,hf0,map_zero,zero_mul] using size_nonneg v a (0 : PowerSeries K)
  have hb : 0 ≤ a * v (4 : K) := mul_nonneg ha.le (v.nonneg _)
  rcases n with _|n
  · simpa only [weight,pow_zero,mul_one,hasse_zero] using coeff_le_size (h 0 0)
  calc
    _ ≤ size v a (hasse (n+1) f) * (a * v (4:K))^(n+1) :=
      mul_le_mul_of_nonneg_right (coeff_le_size (h _ _)) (pow_nonneg hb _)
    _ ≤ v (2:K) * size v a f := by rw [mul_comm]; exact scaled hna ha h hf0 (by omega)
    _ ≤ size v a f := mul_le_of_le_one_left (size_nonneg ..) (nat_le_one hna 2)

/-- One quadratic step costs only the absolute value of four in
radius. In particular it costs nothing at any odd finite place. -/
theorem anti_radius (hna : IsNonarchimedean v) (ha : 0 < a)
    (h : ∀ i j : ℕ, HasGaussNorm v a (hasse i f * hasse j f)) :
    HasGaussNorm v (a * v (4:K)) f := bounded_of_le (anti_weight hna ha h)

end
end ZilberPink.Jets

/-!
## Functions changing only by a sign

Differentiation in the base coordinate commutes with a deck
transformation. All pairwise products of the divided derivatives of
a function transforming by signs are therefore invariant.
-/

namespace ZilberPink.ArithmeticFrame.JetBound

open Function RiemannCover FrameTaylor
noncomputable section

variable {P : Finset ℂ} {n : ℕ} {M : Model P n}
  {G T : Type} [Group G] [Group T] {L : FieldOfConstants} {z : ℂ}
  {x : M.Ω} {v : AbsoluteValue L ℝ} {a : ℝ} {f : M.Ω → ℂ}

theorem divided_neg (f : M.Ω → ℂ) (j : ℕ) :
    divided M (-f) j = -divided M f j := by
  have hi : iterDiff M (-f) j = -iterDiff M f j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [iterDiff,iterDiff,ih]
      funext y
      exact deriv.neg
  funext y
  simp only [divided,hi,Pi.neg_apply,mul_neg]

theorem divided_arrow (A : Arrow M M) (f : M.Ω → ℂ) (j : ℕ) :
    divided M (f ∘ A.map) j = divided M f j ∘ A.map := by
  have hi : iterDiff M (f ∘ A.map) j = iterDiff M f j ∘ A.map := by
    induction j with
    | zero => rfl
    | succ j ih => rw [iterDiff,iterDiff,ih,diff_arrow]
  funext y
  simp only [divided,hi,comp_apply]

def Invariant (D : Deck M G) (e : T →* G) (f : M.Ω → ℂ) : Prop :=
  ∀ t, f ∘ D.act (e t) = f

def Signed (D : Deck M G) (e : T →* G) (f : M.Ω → ℂ) : Prop :=
  ∀ t, f ∘ D.act (e t) = f ∨ f ∘ D.act (e t) = -f

def InvariantBound (D : Deck M G) (e : T →* G) (L : FieldOfConstants)
    (z : ℂ) (x : M.Ω) (v : AbsoluteValue L ℝ) (a : ℝ) : Prop :=
  ∀ f, Defined L M z f → Invariant D e f → PowerSeries.HasGaussNorm v a (value L M x f)

theorem Signed.products {D : Deck M G} {e : T →* G} (hs : Signed D e f) (i j : ℕ) :
    Invariant D e (fun y => divided M f i y * divided M f j y) := by
  intro t
  funext y
  have ht (k : ℕ) : divided M f k (D.act (e t) y) = divided M (f ∘ D.act (e t)) k y :=
    congrFun (divided_arrow (D.arrow (e t)) f k).symm y
  simp only [comp_apply,ht]
  rcases hs t with he|he
  · rw [he]
  · rw [he,divided_neg,divided_neg,Pi.neg_apply,Pi.neg_apply,neg_mul_neg]

theorem signed_radius (D : Deck M G) (h : M.IsArithmetic) (e : T →* G)
    (hx : (M.π x).val = z) (hna : IsNonarchimedean v) (ha : 0 < a)
    (hlow : InvariantBound D e L z x v a) (hf : Defined L M z f) (hs : Signed D e f) :
    PowerSeries.HasGaussNorm v (a * v (4:L)) (value L M x f) := by
  apply Jets.anti_radius hna ha
  intro i j
  have hi := hf.divided h i
  have hj := hf.divided h j
  have H := hlow _ (hi.mul hj h) (hs.products i j)
  rwa [hi.value_mul hj h hx,hf.value_divided h hx,hf.value_divided h hx] at H

end
end ZilberPink.ArithmeticFrame.JetBound

namespace ZilberPink.ArithmeticFrame.JetBound

open Function RiemannCover FrameTaylor
noncomputable section

variable {P : Finset ℂ} {n : ℕ} {M : Model P n}
  {G T : Type} [Group G] [Group T] {L : FieldOfConstants} {z : ℂ}
  {x : M.Ω} {v : AbsoluteValue L ℝ} {a : ℝ} {f : M.Ω → ℂ}

private theorem cosets (D : Deck M G) (e : T →* G) (H : Subgroup T)
    (hH : H.index = 2) (hf : Invariant D (e.comp H.subtype) f)
    {t u : T} (h : t ∈ H ↔ u ∈ H) : f ∘ D.act (e t) = f ∘ D.act (e u) := by
  have hm : t * u⁻¹ ∈ H := by rw [Subgroup.mul_mem_iff_of_index_two hH, H.inv_mem_iff]; exact h
  funext y
  have he := congrFun (hf ⟨_,hm⟩) (D.act (e u) y)
  change f (D.act (e (t * u⁻¹)) (D.act (e u) y)) = f (D.act (e u) y) at he
  unfold Deck.act at he
  rw [← D.mul,← map_mul,inv_mul_cancel_right] at he
  exact he

private theorem split (D : Deck M G) (e : T →* G) (H : Subgroup T)
    (hH : H.index = 2) (hf : Invariant D (e.comp H.subtype) f) {u : T} (hu : u ∉ H) :
    let g := f ∘ D.act (e u)
    Signed D e (fun y => f y + g y) ∧ Signed D e (fun y => f y - g y) := by
  let g := f ∘ D.act (e u)
  have swap (t : T) :
      (f ∘ D.act (e t) = f ∧ g ∘ D.act (e t) = g) ∨
      (f ∘ D.act (e t) = g ∧ g ∘ D.act (e t) = f) := by
    have hp : g ∘ D.act (e t) = f ∘ D.act (e (u*t)) := by
      funext y
      change f (D.act (e u) (D.act (e t) y)) = f (D.act (e (u*t)) y)
      unfold Deck.act
      rw [map_mul,D.mul]
    rw [hp]
    by_cases ht : t ∈ H
    · left
      refine ⟨hf ⟨t,ht⟩,cosets D e H hH hf ?_⟩
      simp [Subgroup.mul_mem_iff_of_index_two hH,hu,ht]
    · right
      refine ⟨cosets D e H hH hf (by simp [ht,hu]), hf ⟨u*t,?_⟩⟩
      simp [Subgroup.mul_mem_iff_of_index_two hH,hu,ht]
  constructor
  · intro t
    left
    change f ∘ D.act (e t) + g ∘ D.act (e t) = f + g
    rcases swap t with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · rw [h₁,h₂]
    · rw [h₁,h₂,add_comm]
  · intro t
    change f ∘ D.act (e t) - g ∘ D.act (e t) = f - g ∨
      f ∘ D.act (e t) - g ∘ D.act (e t) = -(f - g)
    rcases swap t with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · left; rw [h₁,h₂]
    · right; rw [h₁,h₂,neg_sub]

/-- Pass a bound on invariants through a subgroup of index two.
The odd part is tested using products of its derivatives. -/
theorem invariant_step [ConnectedSpace M.Ω] (D : Deck M G) (h : M.IsArithmetic)
    (e : T →* G) (H : Subgroup T) (hH : H.index = 2)
    (hx : (M.π x).val = z) (hna : IsNonarchimedean v) (ha : 0 < a)
    (hlow : InvariantBound D e L z x v a) :
    InvariantBound D (e.comp H.subtype) L z x v (a * v (4:L)) := by
  intro f hf hi
  obtain ⟨u,hu,_⟩ := Subgroup.index_eq_two_iff_exists_notMem_and.mp hH
  let g := f ∘ D.act (e u)
  have hg : Defined L M z g := hf.pull h h (D.arrow (e u))
  let even := fun y => f y + g y
  let odd := fun y => f y - g y
  obtain ⟨he,ho⟩ := split D e H hH hi hu
  have h₁ : Defined L M z even := hf.add hg h
  have h₂ : Defined L M z odd := by
    simpa [odd,sub_eq_add_neg] using hf.add ((Defined.const h (-1)).mul hg h) h
  have h₃ : Defined L M z (fun _ => ((1/2:ℚ):ℂ)) := Defined.const h _
  have hr : 0 ≤ a * v (4:L) := mul_nonneg ha.le (v.nonneg _)
  have hsum := Jets.bounded_add hna hr (signed_radius D h e hx hna ha hlow h₁ he)
    (signed_radius D h e hx hna ha hlow h₂ ho)
  have heq : f = fun y => ((1/2:ℚ):ℂ) * (even y + odd y) := by funext y; dsimp [even,odd]; push_cast; ring
  rw [heq,h₃.value_mul (h₁.add h₂ h) h hx,h₁.value_add h₂ h hx, Defined.value_const h hx]
  exact Jets.bounded_mul hna hr (Jets.bounded_const _) hsum

end
end ZilberPink.ArithmeticFrame.JetBound

/-!
## Taylor estimates through a tower of dyadic covers

The estimate is in the coordinate on the base of the cover. Passing
to a subgroup of index two multiplies the radius by the absolute
value of four. Repeating this step accounts for the whole group
without changing the coordinate.
-/

namespace ZilberPink.ArithmeticFrame.JetBound

open Function RiemannCover FrameTaylor
noncomputable section

variable {P : Finset ℂ} {n : ℕ} {M : Model P n} [ConnectedSpace M.Ω]
  {G T : Type} [Group G] [Group T] [Finite T] {L : FieldOfConstants} {z : ℂ}
  {x : M.Ω} {v : AbsoluteValue L ℝ} {a : ℝ} {f : M.Ω → ℂ}

theorem tower_map (D : Deck M G) (h : M.IsArithmetic) (e : T →* G)
    {k : ℕ} (hk : Nat.card T = 2^k)
    (hx : (M.π x).val = z) (hna : IsNonarchimedean v) (ha : 0 < a)
    (hlow : InvariantBound D e L z x v a) (hf : Defined L M z f) :
    PowerSeries.HasGaussNorm v (a * v (4:L)^k) (value L M x f) := by
  induction k generalizing T a with
  | zero =>
    rw [pow_zero,mul_one]
    haveI := (Nat.card_eq_one_iff_unique.mp hk).1
    apply hlow f hf
    intro t
    rw [Subsingleton.elim t 1,map_one]
    funext y
    exact congrArg f (D.one y)
  | succ k ih =>
    have hd : 2^k ∣ Nat.card T := by rw [hk,pow_succ]; exact dvd_mul_right ..
    obtain ⟨H,hH⟩ := Sylow.exists_subgroup_card_pow_prime 2 hd
    have hindex : H.index = 2 := by
      have hm := H.card_mul_index
      rw [hk,hH,pow_succ] at hm
      exact mul_left_cancel₀ (by positivity) hm
    have hnext := invariant_step D h e H hindex hx hna ha hlow
    have hp : 0 < a * v (4:L) := mul_pos ha (v.pos (by norm_num))
    rw [pow_succ',← mul_assoc]
    exact ih (e.comp H.subtype) hH hp hnext

/-- A radius controlling all the invariants of a subgroup of order
`2^k` controls the whole algebra at a radius multiplied by `v(4)^k`. -/
theorem tower [Finite G] (D : Deck M G) (h : M.IsArithmetic) (H : Subgroup G)
    {k : ℕ} (hk : Nat.card H = 2^k)
    (hx : (M.π x).val = z) (hna : IsNonarchimedean v) (ha : 0 < a)
    (hlow : ∀ u, Defined L M z u → (∀ g ∈ H, u ∘ D.act g = u) →
      PowerSeries.HasGaussNorm v a (value L M x u))
    (hf : Defined L M z f) :
    PowerSeries.HasGaussNorm v (a * v (4:L)^k) (value L M x f) :=
  tower_map D h H.subtype hk hx hna ha
    (fun u hu hi => hlow u hu (fun g hg => hi ⟨g,hg⟩)) hf

end
end ZilberPink.ArithmeticFrame.JetBound

namespace ZilberPink.ArithmeticFrame.JetBound

open Set Function Filter RiemannCover FrameTaylor MonoidAlgebra
noncomputable section
variable {P : Finset ℂ} {n l : ℕ} {M : Model P n} {N : Model P l}
  {G H : Type} [Group G] [Group H] [Fintype G] [Fintype H]
  (D : Deck M G) {D' : Deck N H} {h' : N.IsArithmetic}
  (A : Frame D' h') (p : Arrow M N) (r : G →* H)
  (hc : ∀ g x, p.map (D.act g x) = D'.act (r g) (p.map x))

theorem frame_pairing (b c : MonoidAlgebra ℂ H) :
    ∑ i, b.coeff i * c.coeff (i⁻¹) = (b*c).coeff 1 := by
  change ∑ i, b i * c (i⁻¹) = (b*c) 1
  rw [mul_apply_left, Finsupp.sum_fintype _ _ (fun _ => zero_mul _)]
  simp only [mul_one]

private def paired (f : M.Ω → ℂ) (i : H) (x : M.Ω) : ℂ :=
  ∑ g : G, (A.inverse (p.map (D.act g x))).coeff (i⁻¹) * f (D.act g x)

omit [Fintype H] in
private theorem paired_invariant (f : M.Ω → ℂ) (i : H) (b : G) (x : M.Ω) :
    paired D A p f i (D.act b x) = paired D A p f i x := by
  let u := fun g : G => (A.inverse (p.map (D.act g x))).coeff (i⁻¹) * f (D.act g x)
  change _ = ∑ g, u g
  rw [← Equiv.sum_comp (Equiv.mulRight b)]
  apply Finset.sum_congr rfl
  intro g _
  change _ = (A.inverse (p.map (D.act (g*b) x))).coeff (i⁻¹) * f (D.act (g*b) x)
  rw [show D.act (g*b) x = D.act g (D.act b x) from D.mul ..]

include hc in
private theorem reconstruction (f : M.Ω → ℂ) (hi : ∀ g ∈ r.ker, f ∘ D.act g = f) :
    ∃ q : ℚ, ∀ x, f x = (q:ℂ) * ∑ i, (A.value (p.map x)).coeff i * paired D A p f i x := by
  classical
  let c := (Finset.univ.filter (fun g => r g = 1)).card
  have hn : c ≠ 0 := Finset.card_ne_zero.mpr ⟨1,by simp⟩
  refine ⟨(c:ℚ)⁻¹, fun x => ?_⟩
  have hv (g : G) : A.value (p.map x) * A.inverse (p.map (D.act g x)) = of ℂ H (r g)⁻¹ := by
    rw [hc, A.inverse_action, ←mul_assoc, A.right, one_mul]
  have hr (g : G) : (of ℂ H (r g)⁻¹).coeff 1 * f (D.act g x) =
      (if r g = 1 then (1:ℂ) else 0) * f x := by
    change (Finsupp.single (r g)⁻¹ (1:ℂ)) 1 * _ = _
    by_cases hg : r g = 1
    · rw [hg, if_pos rfl, show f (D.act g x) = f x from congrFun (hi g hg) x]
      simp
    simp [hg]
  have he : ∑ i, (A.value (p.map x)).coeff i * paired D A p f i x = (c:ℂ) * f x := by
    simp only [paired, Finset.mul_sum, ←mul_assoc]
    rw [Finset.sum_comm]
    simp only [←Finset.sum_mul,frame_pairing,hv,hr,Finset.sum_boole,c]
  rw [he]
  simp [hn]

variable {L : FieldOfConstants} {z : ℂ} {v : AbsoluteValue L ℝ} {a : ℝ}

include hc in
/-- Average against the inverse frame on the lower cover. Each sum
is invariant under every deck transformation, so only the punctures
can restrict its Taylor radius. -/
theorem invariant_bound [ConnectedSpace M.Ω] (h : M.IsArithmetic)
    (hna : IsNonarchimedean v) (ha : 0 < a)
    (hp : ∀ t ∈ P, ∃ c : L, (c:ℂ) = t-z ∧ a ≤ v c)
    (hA : ∀ i, Bound v a N z (A.coefficient i)) {f : M.Ω → ℂ}
    (hf : Defined L M z f) (hi : ∀ g ∈ r.ker, f ∘ D.act g = f) :
    Bound v a M z f := by
  have hl (i : Bool × H) : Bound v a M z (A.coefficient i ∘ p.map) := by
    let hu := (hA i).defined
    refine ⟨hu.pull h' h p, fun x hx => ?_⟩
    rw [hu.value_pull h' h p hx]
    exact (hA i).bound _ (by rw [p.proj,hx])
  have hb (i : H) : Bound v a M z (paired D A p f i) := by
    have ht : Defined L M z (paired D A p f i) := by
      exact Defined.sum h Finset.univ fun g => (((hl (false, i⁻¹)).defined.mul hf h).pull h h (D.arrow g))
    exact ⟨ht, fun _ hx => rational_bound D h ht (paired_invariant D A p f i) hna ha hp hx⟩
  obtain ⟨q,he⟩ := reconstruction D A p r hc f hi
  rw [funext he]
  exact Bound.mul h hna ha (Bound.const h q) (Bound.sum h hna ha Finset.univ fun i =>
    Bound.mul h hna ha (hl (true, i)) (hb i))

include hc in
/-- A step with group of order 2^k reduces the lower radius by
at most |4|^k. There is no loss where |2| = 1. -/
theorem step [ConnectedSpace M.Ω] (h : M.IsArithmetic)
    {k : ℕ} (hk : Nat.card r.ker = 2^k) (hna : IsNonarchimedean v) (ha : 0 < a)
    (hp : ∀ t ∈ P, ∃ c : L, (c:ℂ) = t-z ∧ a ≤ v c)
    (hA : ∀ i, Defined L N z (A.coefficient i))
    (hb : ∀ y, (N.π y).val = z → ∀ i, PowerSeries.HasGaussNorm v a (value L N y (A.coefficient i)))
    (x : M.Ω) (hx : (M.π x).val = z) (f : M.Ω → ℂ) (hf : Defined L M z f) :
    PowerSeries.HasGaussNorm v (a*v (4:L)^k) (value L M x f) := by
  refine tower D h r.ker hk hx hna ha ?_ hf
  intro u hu hi
  exact (invariant_bound D A p r hc h hna ha hp
    (fun i => ⟨hA i, fun y hy => hb y hy i⟩) hu hi).bound x hx

end
end ZilberPink.ArithmeticFrame.JetBound
