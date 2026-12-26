import ZilberPink.Spectrum.Square.Scaffold
import ZilberPink.Spectrum.Hadamard

/-!
# The lengths of paths covered by the scaffold

For an upper bound, span each support by the successive edges of
the path. For a lower bound, charge one width per piece. Passing
through an arbitrary intermediate point costs at most one extra
width of the piece containing it.
-/

namespace ZilberPink.Spectrum.Scaffold
open Tensor
noncomputable section
variable {ι : Type} [DecidableEq ι]

private theorem walk (w : Finset ι → ℝ) (d : ι → ι → ℝ) (h₀ : ∀ i, w {i} = 0)
    (h : ∀ s i j, i ∈ s → w (insert j s) ≤ w s + d i j) {m : ℕ} (g : Fin (m+1) → ι) :
    w (Finset.univ.image g) ≤ ∑ i : Fin m, d (g i.castSucc) (g i.succ) := by
  induction m with
  | zero => simp [h₀]
  | succ m ih =>
    let f := fun i : Fin (m+1) => g i.castSucc
    have he : Finset.univ.image g = insert (g (Fin.last (m+1))) (Finset.univ.image f) := by
      ext i
      simp only [Finset.mem_image,Finset.mem_univ,true_and,Finset.mem_insert]
      constructor
      · rintro ⟨j,rfl⟩
        exact Fin.lastCases (Or.inl rfl) (fun j => Or.inr ⟨j,rfl⟩) j
      rintro (rfl | ⟨j,rfl⟩)
      · exact ⟨_,rfl⟩
      exact ⟨j.castSucc,rfl⟩
    rw [he,Fin.sum_univ_castSucc]
    exact (h _ _ _ (Finset.mem_image_of_mem f (Finset.mem_univ (Fin.last m)))).trans
      (add_le_add_left (ih f) _)

variable {k : ℕ} (a : Anchor ι k) (w : Finset (Sites ι k) → ℝ)

def lineWidth (l : Line k) := ∑ j : Piece k, w (support a l j)

def lineLength (d : Sites ι k → Sites ι k → ℝ) (l : Line k) :=
  (∑ i : Fin (size k), d (.inr (point l i.castSucc)) (.inr (point l i.succ))) +
    ∑ b : Bool, d (.inl (a l b)) (.inr (point l (endpoint k b)))

private theorem steps_sum (d : Coord k → Coord k → ℝ) :
    ∑ j : Fin (k+1), ∑ i : Fin (k+1), d (step j i.castSucc) (step j i.succ) =
      ∑ i : Fin (size k), d i.castSucc i.succ := by
  let e : Fin (k+1) × Fin (k+1) ≃ Fin (size k) :=
    finProdFinEquiv.trans (finCongr (pow_two _).symm)
  rw [←e.sum_comp,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have he : (e (j,i)).val = j.val*(k+1)+i.val := by
    change i.val+(k+1)*j.val = _
    ring
  congr 1 <;> apply Fin.ext <;> simp [step,he,Nat.add_assoc]

theorem width_le_length (d : Sites ι k → Sites ι k → ℝ) (h₀ : ∀ i, w {i} = 0)
    (h : ∀ s i j, i ∈ s → w (insert j s) ≤ w s + d i j) (l : Line k) :
    lineWidth a w l ≤ lineLength a d l := by
  rw [lineWidth,Fintype.sum_sum_type,lineLength,
    ← steps_sum (fun i j => d (.inr (point l i)) (.inr (point l j)))]
  apply add_le_add
  · exact Finset.sum_le_sum fun j _ => walk w d h₀ h (fun i => .inr (point l (step j i)))
  refine Finset.sum_le_sum fun b _ => ?_
  rw [support,Finset.pair_comm]
  simpa only [h₀,zero_add] using h _ _ (.inr (point l (endpoint k b))) (Finset.mem_singleton_self (.inl (a l b)))

theorem spectral_length [Fintype ι] {K : Type*} [Field K] (f : Tensor (Sites ι k) K →+* ℝ)
    (hf : MonotoneMap (· ≤ ·) f) :
    ∑ l, lineWidth a (width f) l ≤ ∑ l, lineLength a (wireDist f) l :=
  Finset.sum_le_sum fun l _ => width_le_length a (width f) (wireDist f) (width_singleton f) (width_insert f hf) l

variable {X : Type*} [PseudoMetricSpace X]

/-- Length of a detour along a chain, allowing variable length bounds. -/
private theorem detour (p r : Fin (k+1) → X) (u : Fin (k+1) → ℝ)
    (hj : ∀ i : Fin k, r i.castSucc = p i.succ) (hu : ∀ i, dist (p i) (r i) ≤ u i)
    (x : X) (j : Fin (k+1)) :
    dist x (p 0) + dist x (r (Fin.last k)) ≤ (∑ i, u i) + dist x (p j) + dist x (r j) - u j := by
  let f i := if i ≤ j then -dist x (p i) else dist x (p i)
  let g i := if i < j then -dist x (r i) else dist x (r i)
  have he (i : Fin k) : g i.castSucc = f i.succ := by
    have ht : i.castSucc < j ↔ i.succ ≤ j := by change i.val < j.val ↔ i.val+1 ≤ j.val; omega
    simp only [g,f,ht,hj]
  have ht : ∑ i, (g i - f i) = dist x (p 0) + dist x (r (Fin.last k)) := by
    rw [Finset.sum_sub_distrib,Fin.sum_univ_castSucc g,Fin.sum_univ_succ f]
    simp_rw [he]
    have hg : g (Fin.last k) = dist x (r (Fin.last k)) := if_neg (not_lt.mpr (Fin.le_last j))
    have hf : f 0 = -dist x (p 0) := if_pos (Fin.zero_le j)
    rw [hf,hg]
    ring
  have h i : g i - f i ≤ u i + if i = j then dist x (p j) + dist x (r j) - u j else 0 := by
    rcases lt_trichotomy i j with hi | rfl | hi
    · simp only [g,f,if_pos hi,if_pos hi.le,if_neg hi.ne,add_zero]
      linarith only [dist_triangle x (r i) (p i), dist_comm (r i) (p i), hu i]
    · simp only [g,f,lt_self_iff_false,le_refl,if_false,if_true]
      linarith
    simp only [g,f,if_neg hi.not_gt,if_neg hi.not_ge,if_neg hi.ne',add_zero]
    linarith only [dist_triangle x (p i) (r i),hu i]
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  rw [ht,Finset.sum_add_distrib,Fintype.sum_ite_eq'] at hh
  linarith only [hh]

variable (z : Sites ι k → X)

def separation (l : Line k) := dist (z (.inl (a l false))) (z (.inl (a l true)))

def excess (l : Line k) (i : Coord k) :=
  dist (z (.inr (point l i))) (z (.inl (a l false))) +
  dist (z (.inr (point l i))) (z (.inl (a l true))) - separation a z l

def both (v : Grid k) := excess a z (false,v.2) v.1 + excess a z (true,v.1) v.2

variable (hd : ∀ s i j, i ∈ s → j ∈ s → dist (z i) (z j) ≤ w s)
include hd

theorem line_bounds (l : Line k) :
    separation a z l ≤ lineWidth a w l ∧ ∀ j i,
      excess a z l (step j i) ≤ lineWidth a w l - separation a z l + w (support a l (.inl j)) := by
  let h j i := z (.inr (point l (step j i)))
  let p j := h j 0
  let r j := h j (Fin.last (k+1))
  let u j := w (support a l (.inl j))
  let A b := z (.inl (a l b))
  have hj (i : Fin k) : r i.castSucc = p i.succ := by simp only [p,r,h,step_joint]
  have hm j i : Sum.inr (point l (step j i)) ∈ support a l (.inl j) := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  have hh j i i' : dist (h j i) (h j i') ≤ u j := hd _ _ _ (hm j i) (hm j i')
  have hs b : dist (z (.inr (point l (endpoint k b)))) (A b) ≤ w (support a l (.inr b)) :=
    hd _ _ _ (by simp [support]) (by simp [support])
  have hw : lineWidth a w l = (∑ j, u j) + w (support a l (.inr false)) + w (support a l (.inr true)) := by
    rw [lineWidth,Fintype.sum_sum_type,Fintype.sum_bool]
    dsimp only [u]
    ring
  have he (x) (j) : dist x (A false) + dist x (A true) ≤
      lineWidth a w l + dist x (p j) + dist x (r j) - u j := by
    have hf : dist (p 0) (A false) ≤ w (support a l (.inr false)) := by simpa [p,h,step_start] using hs false
    have ht : dist (r (Fin.last k)) (A true) ≤ w (support a l (.inr true)) := by simpa [r,h,step_end] using hs true
    linarith only [hw,hf,ht,dist_triangle x (p 0) (A false),dist_triangle x (r (Fin.last k)) (A true),
      detour p r u hj (fun i => hh i _ _) x j]
  constructor
  · have hp : dist (p 0) (r 0) ≤ u 0 := hh _ _ _
    change dist (A false) (A true) ≤ _
    linarith only [dist_triangle (A false) (p 0) (A true),dist_comm (A false) (p 0),dist_self (p 0),he (p 0) 0,hp]
  intro j i
  change dist (h j i) (A false) + dist (h j i) (A true) - _ ≤ _ - _ + u j
  have hp : dist (h j i) (p j) ≤ u j := hh _ _ _
  have hr : dist (h j i) (r j) ≤ u j := hh _ _ _
  linarith only [he (h j i) j,hp,hr]

private theorem line_sum (l : Line k) :
    ∑ i, excess a z l i ≤ (size k+1)*(lineWidth a w l - separation a z l) + (k+2)*lineWidth a w l := by
  choose j i he using step_covers (k:=k)
  let f (p : Coord k) := (j p,i p)
  have hinj : Function.Injective f := by
    intro p q h
    exact (he p).symm.trans ((congrArg (fun t => step t.1 t.2) h).trans (he q))
  have hw (t) : 0 ≤ w (support a l t) := by
    obtain ⟨x,hx⟩ := support_nonempty a l t
    exact dist_nonneg.trans (hd _ _ _ hx hx)
  let g (p : Fin (k+1) × Fin (k+2)) := w (support a l (.inl p.1))
  have ht : ∑ p, g (f p) ≤ (k+2)*lineWidth a w l := calc
    _ = ∑ y ∈ Finset.univ.image f, g y := (Finset.sum_image hinj.injOn).symm
    _ ≤ ∑ y, g y := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hw _)
    _ = (k+2) * ∑ m, w (support a l (.inl m)) := by
      simp only [Fintype.sum_prod_type,g,Finset.sum_const,Finset.card_fin,nsmul_eq_mul,Nat.cast_add,
        Nat.cast_ofNat,Finset.mul_sum]
    _ ≤ _ := by
      rw [lineWidth,Fintype.sum_sum_type]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => hw _))) (by positivity)
  calc
    _ ≤ ∑ p, (lineWidth a w l - separation a z l + g (f p)) := Finset.sum_le_sum fun p _ => by
      simpa only [he] using (line_bounds a w z hd l).2 (j p) (i p)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
      exact add_le_add_right ht _

/-- Both directions through each grid point are counted once. -/
theorem excess_bound :
    ∑ p, both a z p ≤ (size k+1)*((∑ l, lineWidth a w l) - ∑ l, separation a z l) +
      (k+2)*∑ l, lineWidth a w l := by
  have he : ∑ p, both a z p = ∑ l, ∑ i, excess a z l i := by
    simp only [both,Finset.sum_add_distrib,Fintype.sum_prod_type,Fintype.sum_bool]
    rw [Finset.sum_comm,add_comm]
  rw [he,← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun l _ => line_sum a w z hd l

end
end ZilberPink.Spectrum.Scaffold

/-!
## Projection onto an approximate square

In a CAT(0) space a short detour lies close to the segment between
its endpoints. Project onto each of two approximately Euclidean
lines to locate their crossing. The bound is linear in the excesses,
so it can be summed even without uniform bounds on the detours.
-/

namespace ZilberPink.Spectrum.Scaffold
open Curvature
noncomputable section
variable {X : Type} [MetricSpace X]

def extra (x a b : X) := dist x a + dist x b - dist a b

private theorem extra_nonneg (x a b : X) : 0 ≤ extra x a b := by
  unfold extra
  linarith only [dist_triangle a x b,dist_comm a x]

private theorem ratio {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, u = t*(u+v) ∧ v = (1-t)*(u+v) := by
  by_cases h : u+v = 0
  · exact ⟨0,by simp,by linarith,by linarith⟩
  have he := div_mul_cancel₀ u h
  refine ⟨u/(u+v),⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩,he.symm,?_⟩
  rw [sub_mul,one_mul,he,add_sub_cancel_left]

private theorem projection (hc : CAT0 X) (x a b : X) (hd : dist a b ≤ 2)
    {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, ∃ p, Splits t a b p ∧ η * dist x p ≤ η^2 + 2 * extra x a b := by
  obtain ⟨t,ht,ha,hb⟩ := ratio (dist_nonneg (x:=x) (y:=a)) (dist_nonneg (x:=x) (y:=b))
  obtain ⟨p,hp⟩ := hc.1.along a b t ht.1 ht.2
  let L := dist x a + dist x b
  let e := extra x a b
  have he : 0 ≤ e := extra_nonneg x a b
  have heq : L = dist a b + e := by unfold L e extra; ring
  change dist x a = t*L at ha
  change dist x b = (1-t)*L at hb
  have hx : dist x p ^2 ≤ 4*e + e^2 := calc
    _ ≤ _ := hc.2 a b x p t ht hp
    _ = t*(1-t)*(2*dist a b*e+e^2) := by rw [ha,hb,heq]; ring
    _ ≤ 2*dist a b*e+e^2 := mul_le_of_le_one_left (by positivity) (by nlinarith only [ht.2,sq_nonneg t])
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right hd he]
  refine ⟨t,ht,p,hp,?_⟩
  change η * dist x p ≤ η^2 + 2*e
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  have hη₂ : η^2 ≤ 4 := by nlinarith only [hη,hη']
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg η),
    mul_le_mul_of_nonneg_right hη₂ (sq_nonneg e),sq_nonneg (η^2)]

private theorem near_segment (hc : CAT0 X) {x a b p : X} {t η : ℝ}
    (ht : t ∈ Set.Icc 0 1) (hp : Splits t a b p) (hη : 0 ≤ η) (hη' : η ≤ 1)
    (ha : dist x a ≤ t+η^2) (hb : dist x b ≤ 1-t+η^2) (hd : 1-η^2 ≤ dist a b) :
    dist x p ≤ 3*η := by
  have hη₂ : η^2 ≤ 1 := by nlinarith only [hη,hη']
  have bound (y : X) (s : ℝ) (hs : s ≤ 1) (hh : dist x y ≤ s+η^2) :
      dist x y ^2 ≤ s^2 + 3*η^2 := by
    refine (pow_le_pow_left₀ dist_nonneg hh 2).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg η),
      mul_le_mul_of_nonneg_right hη₂ (sq_nonneg η)]
  have he : 1-2*η^2 ≤ dist a b ^2 := by
    linarith only [pow_le_pow_left₀ (sub_nonneg.mpr hη₂) hd 2,sq_nonneg (η^2)]
  have hu := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  have hv : t*(1-t) ≤ 1 := by nlinarith only [ht.2,sq_nonneg t]
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  linarith only [hc.2 a b x p t ht hp,
    mul_le_mul_of_nonneg_left (bound a t ht.2 ha) (sub_nonneg.mpr ht.2),
    mul_le_mul_of_nonneg_left (bound b (1-t) (sub_le_self _ ht.1) hb) ht.1,
    mul_le_mul_of_nonneg_left he hu,mul_le_mul_of_nonneg_right hv (sq_nonneg η),sq_nonneg η]

private theorem near_line (hc : CAT0 X) (x a b : X) (f : ℝ → X)
    {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1) (ha : dist a (f 0) ≤ η^2) (hb : dist b (f 1) ≤ η^2)
    (hf : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ s ∈ Set.Icc (0:ℝ) 1, |dist (f t) (f s) - (|t-s|)| ≤ η^2) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, η*dist x (f t) ≤ 12*η^2 + 2*extra x a b := by
  have hd : |dist (f 0) (f 1) - 1| ≤ η^2 := by simpa using hf 0 (by simp) 1 (by simp)
  have hu : dist (f 0) (f 1) ≤ 2 := by nlinarith only [(abs_le.mp hd).2,hη,hη']
  obtain ⟨t,ht,p,hp,hx⟩ := projection hc x (f 0) (f 1) hu hη hη'
  have h₀ := (abs_le.mp (hf t ht 0 (by simp))).2
  have h₁ := (abs_le.mp (hf t ht 1 (by simp))).2
  rw [sub_zero,abs_of_nonneg ht.1] at h₀
  rw [abs_of_nonpos (sub_nonpos.mpr ht.2)] at h₁
  have hv := near_segment hc (x:=f t) ht hp hη hη' (by linarith only [h₀])
    (by linarith only [h₁]) (by linarith only [(abs_le.mp hd).1])
  have he : extra x (f 0) (f 1) ≤ extra x a b + 4*η^2 := by
    unfold extra
    linarith only [ha,hb,dist_triangle x a (f 0),dist_triangle x b (f 1),
      dist_triangle a (f 0) b,dist_triangle (f 0) (f 1) b,dist_comm (f 1) b]
  refine ⟨t,ht,?_⟩
  rw [dist_comm] at hv
  linarith only [hx,he,mul_le_mul_of_nonneg_left hv hη,mul_le_mul_of_nonneg_left (dist_triangle x p (f t)) hη]

def square : Set ℂ := {z | z.re ∈ Set.Icc 0 1 ∧ z.im ∈ Set.Icc 0 1}

def Approx (f : ℂ → X) (δ : ℝ) : Prop :=
  ∀ a ∈ square, ∀ b ∈ square, |dist (f a) (f b) - dist a b| ≤ δ

theorem horizontal (u v t : ℝ) : dist (⟨u,t⟩:ℂ) ⟨v,t⟩ = |u-v| := by
  rw [dist_eq_norm]
  let z := (⟨u,t⟩:ℂ) - ⟨v,t⟩
  exact le_antisymm (by simpa [z] using Complex.norm_le_abs_re_add_abs_im z) (Complex.abs_re_le_norm z)

theorem vertical (u v t : ℝ) : dist (⟨t,u⟩:ℂ) ⟨t,v⟩ = |u-v| := by
  rw [dist_eq_norm]
  let z := (⟨t,u⟩:ℂ) - ⟨t,v⟩
  exact le_antisymm (by simpa [z] using Complex.norm_le_abs_re_add_abs_im z) (Complex.abs_im_le_norm z)

/-- No continuity of the approximate parametrization is needed. -/
theorem near_crossing (hc : CAT0 X) (f : ℂ → X) {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1)
    (hf : Approx f (η^2)) (x a b c d : X) {u v : ℝ} (hu : u ∈ Set.Icc 0 1) (hv : v ∈ Set.Icc 0 1)
    (ha : dist a (f ⟨0,v⟩) ≤ η^2) (hb : dist b (f ⟨1,v⟩) ≤ η^2)
    (hc' : dist c (f ⟨u,0⟩) ≤ η^2) (hd : dist d (f ⟨u,1⟩) ≤ η^2) :
    η*dist x (f ⟨u,v⟩) ≤ 38*η^2 + 4*(extra x a b + extra x c d) := by
  obtain ⟨t,ht,hr⟩ := near_line hc x a b (fun t => f ⟨t,v⟩) hη hη' ha hb (fun t ht s hs => by
    simpa only [horizontal] using hf ⟨t,v⟩ ⟨ht,hv⟩ ⟨s,v⟩ ⟨hs,hv⟩)
  obtain ⟨s,hs,hc''⟩ := near_line hc x c d (fun s => f ⟨u,s⟩) hη hη' hc' hd (fun t ht s hs => by
    simpa only [vertical] using hf ⟨u,t⟩ ⟨hu,ht⟩ ⟨u,s⟩ ⟨hu,hs⟩)
  have hd₁ := (abs_le.mp (hf ⟨t,v⟩ ⟨ht,hv⟩ ⟨u,v⟩ ⟨hu,hv⟩)).2
  have hd₂ := (abs_le.mp (hf ⟨t,v⟩ ⟨ht,hv⟩ ⟨u,s⟩ ⟨hu,hs⟩)).1
  have hd₃ : |t-u| ≤ dist (⟨t,v⟩:ℂ) ⟨u,s⟩ := by
    rw [dist_eq_norm]
    exact Complex.abs_re_le_norm ((⟨t,v⟩:ℂ) - ⟨u,s⟩)
  rw [horizontal] at hd₁
  have hx : dist x (f ⟨u,v⟩) ≤ 2*dist x (f ⟨t,v⟩) + dist x (f ⟨u,s⟩) + 2*η^2 := by
    linarith only [hd₁,hd₂,hd₃,dist_triangle x (f ⟨t,v⟩) (f ⟨u,v⟩),
      dist_triangle (f ⟨t,v⟩) x (f ⟨u,s⟩),dist_comm (f ⟨t,v⟩) x]
  linarith only [hr,hc'',extra_nonneg x c d,mul_le_mul_of_nonneg_left hx hη,
    mul_le_mul_of_nonneg_right hη' (sq_nonneg η)]

end
end ZilberPink.Spectrum.Scaffold

/-!
## Mean deviation of a placed scaffold

The reference square and the anchor locations are approximate.
A near-minimal sum of widths forces a small mean distance from
the prescribed grid. No bound on the largest distance is assumed.
-/

namespace ZilberPink.Spectrum.Scaffold
open Curvature Filter
noncomputable section
variable {k : ℕ}

def level (i : Coord k) := (i.val:ℝ) / size k

def location (p : Grid k) : ℂ := ⟨level p.1,level p.2⟩

def anchors {ι : Type} (a : ℂ → ι) (k : ℕ) : Anchor ι k :=
  fun l s => a (location (point l (endpoint k s)))

theorem size_pos (k : ℕ) : 0 < size k := by unfold size; positivity

theorem level_mem (i : Coord k) : level i ∈ Set.Icc 0 1 :=
  ⟨by unfold level; positivity,(div_le_one (Nat.cast_pos.mpr (size_pos k))).mpr (Nat.cast_le.mpr (by omega))⟩

theorem location_mem (p : Grid k) : location p ∈ square := ⟨level_mem p.1,level_mem p.2⟩

@[simp] theorem level_start (k : ℕ) : level (endpoint k false) = 0 := by simp [level,endpoint]
@[simp] theorem level_end (k : ℕ) : level (endpoint k true) = 1 := by simp [level,endpoint,(size_pos k).ne']

theorem length_one (l : Line k) :
    dist (location (point l (endpoint k false))) (location (point l (endpoint k true))) = 1 := by
  obtain ⟨b,i⟩ := l
  cases b <;> simp [point,location]

variable {ι X : Type} [MetricSpace X] (a : Anchor ι k) (z : Sites ι k → X) (f : ℂ → X) {δ : ℝ}

def Anchored (δ : ℝ) : Prop := ∀ l b, dist (z (.inl (a l b))) (f (location (point l (endpoint k b)))) ≤ δ

theorem anchor_lower (hf : Approx f δ) (ha : Anchored a z f δ) (l : Line k) :
    1-3*δ ≤ separation a z l := by
  let x b := location (point l (endpoint k b))
  let A b := z (.inl (a l b))
  have eq : dist (x false) (x true) = 1 := length_one l
  have h := (abs_le.mp (hf (x false) (location_mem _) (x true) (location_mem _))).1
  have hs b : dist (A b) (f (x b)) ≤ δ := ha l b
  change 1-3*δ ≤ dist (A false) (A true)
  linarith only [hs false,hs true,h,eq,dist_comm (f (x false)) (A false),
    dist_triangle (f (x false)) (A false) (f (x true)),dist_triangle (A false) (A true) (f (x true))]

theorem separation_lower (hf : Approx f δ) (ha : Anchored a z f δ) :
    2*(size k+1)*(1-3*δ) ≤ ∑ l, separation a z l := by
  have h := Finset.sum_le_sum (s:=Finset.univ) fun l _ => anchor_lower a z f hf ha l
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat] using h

theorem grid_distance (hc : CAT0 X) {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1) (hf : Approx f (η^2))
    (ha : Anchored a z f (η^2)) (p : Grid k) :
    η*dist (z (.inr p)) (f (location p)) ≤ 38*η^2 + 4*both a z p := by
  let A l b := z (.inl (a l b))
  let u := (false,p.2)
  let v := (true,p.1)
  exact near_crossing hc f hη hη' hf (z (.inr p)) (A u false) (A u true) (A v false) (A v true)
    (level_mem p.1) (level_mem p.2)
    (by simpa [u,location,point] using ha u false) (by simpa [u,location,point] using ha u true)
    (by simpa [v,location,point] using ha v false) (by simpa [v,location,point] using ha v true)

variable [DecidableEq ι] (w : Finset (Sites ι k) → ℝ)
    (hd : ∀ s i j, i ∈ s → j ∈ s → dist (z i) (z j) ≤ w s)
include hd

/-- A direct bound in terms of the total label width and endpoint distances. -/
theorem distance_sum (hc : CAT0 X) {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1) (hf : Approx f (η^2))
    (ha : Anchored a z f (η^2)) :
    η * ∑ p, dist (z (.inr p)) (f (location p)) ≤ 38*η^2*(size k+1)^2 +
      4*((size k+1)*((∑ l, lineWidth a w l) - ∑ l, separation a z l) + (k+2)*∑ l, lineWidth a w l) := by
  have h := Finset.sum_le_sum (s:=Finset.univ) fun p _ => grid_distance a z f hc hη hη' hf ha p
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at h
  linarith only [h,excess_bound a w z hd]

/-- The grid has (J+1)² points. The hypothesis on k holds
eventually for any fixed positive tolerance. -/
theorem mean_distance (hc : CAT0 X) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1) (hf : Approx f (η^2))
    (ha : Anchored a z f (η^2)) (hk : (k:ℝ)+2 ≤ η^2*(size k+1))
    (hs : ∑ l, lineWidth a w l ≤ (2+η^2)*(size k+1)) :
    ∑ p, dist (z (.inr p)) (f (location p)) ≤ 78*η*(size k+1)^2 := by
  have he := separation_lower a z f hf ha
  let n := (size k:ℝ)+1
  have hn : 0 ≤ n := by unfold n; positivity
  let t := ∑ l, lineWidth a w l
  have hh : t ≤ 3*n :=
    hs.trans (mul_le_mul_of_nonneg_right (by nlinarith only [hη,hη']) hn)
  have h₁ : t - (∑ l, separation a z l) ≤ 7*η^2*n := by
    unfold t n
    linarith only [hs,he]
  have h₂ : (k+2)*t ≤ (η^2*n)*(3*n) :=
    (mul_le_mul_of_nonneg_left hh (by positivity)).trans (mul_le_mul_of_nonneg_right hk (by positivity))
  have h := distance_sum a z f w hd hc hη.le hη' hf ha
  change η * (∑ p, dist (z (.inr p)) (f (location p))) ≤ 38*η^2*n^2 +
    4*(n*(t-∑ l, separation a z l) + (k+2)*t) at h
  change _ ≤ 78*η*n^2
  apply le_of_mul_le_mul_left _ hη
  linarith only [h,h₂,mul_le_mul_of_nonneg_left h₁ hn]

omit hd in
theorem piece_small {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (k:ℝ)+2 ≤ ε*(size k+1) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (2/ε)
  filter_upwards [eventually_ge_atTop N] with k hk
  have ht : 2 ≤ ε*((k:ℝ)+1) := by
    have he := (div_lt_iff₀ hε).mp (hN.trans_le (Nat.cast_le.mpr hk))
    linarith only [he,hε]
  simp only [size,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_right ht (show (0:ℝ) ≤ k+1 by positivity),Nat.cast_nonneg (α:=ℝ) k,hε]

end
end ZilberPink.Spectrum.Scaffold
