import ZilberPink.CMIndexPeriods
import ZilberPink.CMFundamentalBound
import ZilberPink.QuadraticSum.Divisors

/-!
# Counting leading coefficients in one class of quadratic forms

Fix a reduced period `z` of discriminant `-m`. The leading
coefficient after an integral change of marking is determined
by the bottom row `(c,d)`, and is proportional to
`‖cz + d‖²`. Bounding it by `X ≥ m` places the bottom row
in a rectangle of area at most a constant times `X/√m`.
-/

namespace ZilberPink.Legendre.CM

open Set Delta
open scoped UpperHalfPlane MatrixGroups
noncomputable section

variable {m : ℕ} {z : ℂ} {a b c : ℤ}

theorem root_equation (hm : 0 < m) (ha : 0 < a) (he : 4*a*c-b^2 = (m:ℤ)) :
    Equation m (formRoot m a b) a b c := by
  have h : (a:ℂ) ≠ 0 := Int.cast_ne_zero.mpr ha.ne'
  have hd : 4*(a:ℂ)*c-b^2 = (m:ℂ) := by exact_mod_cast he
  have hs : (Real.sqrt m : ℂ)^2 = m := by
    rw [←Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _),Complex.ofReal_natCast]
  refine ⟨?_,ha,?_,he⟩
  · have hh : 0 < (a:ℝ) := Int.cast_pos.mpr ha
    simp [formRoot,Complex.div_im,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
    positivity
  unfold formRoot
  field_simp
  linear_combination hd + (Real.sqrt m : ℂ)^2 * Complex.I_sq - hs

theorem points_im_le (h : z ∈ Points m) : 2*z.im ≤ Real.sqrt m := by
  obtain ⟨a,b,c,h⟩ := h
  have ha : (1:ℝ) ≤ a := by exact_mod_cast h.pos
  rw [h.sqrt_eq]
  exact mul_le_mul_of_nonneg_right (by linarith) h.upper.le

private def box (r : ℝ) : Finset ℤ := Finset.Icc (-⌊r⌋) ⌊r⌋

private theorem mem_box {n : ℤ} {r : ℝ} (h : |(n:ℝ)| ≤ r) : n ∈ box r := by
  rw [←Int.cast_abs,←Int.le_floor] at h
  exact Finset.mem_Icc.mpr (abs_le.mp h)

private theorem card_box {r : ℝ} (hr : 1 ≤ r) : ((box r).card:ℝ) ≤ 3*r := by
  have h : 0 ≤ ⌊r⌋ := Int.floor_nonneg.mpr (by linarith)
  have he : ((box r).card:ℤ) = 2*⌊r⌋+1 := by unfold box; rw [Int.card_Icc];omega
  have he' : ((box r).card:ℝ) = 2*(⌊r⌋:ℤ)+1 := by exact_mod_cast he
  linarith [Int.floor_le r]

def leadingClass (m : ℕ) (X : ℝ) (u : ℂ) : Set ℕ :=
  {n | (n:ℝ) ≤ X ∧ ∃ (z : ℂ) (b c : ℤ), Equation m z n b c ∧ Primitive n b c ∧ J z = u}

def leadingSet (m : ℕ) (X : ℝ) : Set ℕ :=
  {n | 0 < n ∧ (n:ℝ) ≤ X ∧ ∃ b c : ℤ, 4*(n:ℤ)*c-b^2 = m ∧ Primitive n b c}

private theorem leadingClass_bound {X : ℝ} (hm : 0 < m) (hX : (m:ℝ) ≤ X)
    (z : ℍ) (hz : z ∈ ModularGroup.fd) (hzm : (z:ℂ) ∈ Points m) :
    (leadingClass m X (J z)).Finite ∧ ((leadingClass m X (J z)).ncard:ℝ) ≤ 36*X/Real.sqrt m := by
  let y := z.im
  let s := Real.sqrt m
  have hy : 0 < y := z.im_pos
  have hy' : 1/2 ≤ y := by nlinarith [ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz]
  have hz' : |z.re| ≤ 1/2 := hz.2
  have hs : 0 < s := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
  have hs' : 2*y ≤ s := points_im_le hzm
  have hsq : s^2 ≤ X := by unfold s; rwa [Real.sq_sqrt (Nat.cast_nonneg _)]
  have hx : 0 ≤ X := (sq_nonneg _).trans hsq
  let r := Real.sqrt (2*y*X/s)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have he : r^2 = 2*y*X/s := Real.sq_sqrt (by positivity)
  have hy'' : y ≤ r := by
    apply (sq_le_sq₀ hy.le hr).mp
    rw [he,le_div_iff₀ hs]
    have ht : y*s ≤ X := (mul_le_mul_of_nonneg_right (show y ≤ s by linarith) hs.le).trans (by simpa [pow_two] using hsq)
    nlinarith only [mul_le_mul_of_nonneg_left ht hy.le,mul_nonneg hy.le hx]
  let f (p : ℤ × ℤ) := ⌊s * Complex.normSq ((p.1:ℂ)*(z:ℂ)+p.2) / (2*y)⌋₊
  let B := (box (r/y)).product (box (2*r))
  have hh : leadingClass m X (J z) ⊆ f '' (B : Set (ℤ × ℤ)) := by
    rintro n ⟨hn,w,b,c,h,_,hj⟩
    obtain ⟨A,hA⟩ := (J_eq_iff h.upper z.im_pos).mp hj
    let u := row (A:MatZ) z 1
    have hv : w.im = y/Complex.normSq u := by rw [←hA,frac_im,A.property,Int.cast_one,one_mul];rfl
    have hu : 0 < Complex.normSq u := Complex.normSq_pos.mpr (row_ne (by rw [A.property];decide) z.im_pos)
    have ha : s * Complex.normSq u = 2*(n:ℝ)*y := by
      have ht := h.sqrt_eq
      rw [Int.cast_natCast,hv,←mul_div_assoc] at ht
      exact (eq_div_iff hu.ne').mp ht
    have hd : ‖u‖ ≤ r := by
      apply (sq_le_sq₀ (norm_nonneg _) hr).mp
      rw [he,Complex.sq_norm,le_div_iff₀ hs,mul_comm,ha]
      nlinarith only [mul_le_mul_of_nonneg_left hn hy.le]
    have hc : |(A 1 0:ℝ)| ≤ r/y := by
      rw [le_div_iff₀ hy]
      simpa [u,row,Complex.mul_im,abs_mul,y,abs_of_pos z.im_pos] using (Complex.abs_im_le_norm u).trans hd
    have hd' : |(A 1 1:ℝ)| ≤ 2*r := by
      have hv' : |(A 1 0:ℝ)*z.re| ≤ r := by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_left (hz'.trans hy') (abs_nonneg _)).trans ((le_div_iff₀ hy).mp hc)
      have hw : |(A 1 0:ℝ)*z.re + A 1 1| ≤ r := by
        simpa [u,row,Complex.mul_re] using (Complex.abs_re_le_norm u).trans hd
      rw [abs_le] at hw hv' ⊢
      constructor <;> linarith
    refine ⟨(A 1 0,A 1 1),Finset.mem_product.mpr ⟨mem_box hc,mem_box hd'⟩,?_⟩
    change ⌊s * Complex.normSq u/(2*y)⌋₊ = n
    rw [ha,show 2*(n:ℝ)*y/(2*y) = n by field_simp,Nat.floor_natCast]
  refine ⟨(B.finite_toSet.image f).subset hh,?_⟩
  have h := (ncard_le_ncard hh (B.finite_toSet.image f)).trans (ncard_image_le B.finite_toSet)
  rw [ncard_coe_finset,show B.card = _ from Finset.card_product _ _] at h
  calc
    _ ≤ ((box (r/y)).card:ℝ)*(box (2*r)).card := by exact_mod_cast h
    _ ≤ 3*(r/y)*(3*(2*r)) := mul_le_mul (card_box (by rwa [le_div_iff₀ hy,one_mul]))
      (card_box (by linarith)) (by positivity) (by positivity)
    _ = 18*r^2/y := by ring
    _ = _ := by rw [he]; change _ = 36*X/s;field_simp;ring

/-- The first-coordinate projection of the primitive forms. -/
theorem leadingSet_bound {X : ℝ} (hm : 0 < m) (hX : (m:ℝ) ≤ X) :
    (leadingSet m X).Finite ∧ ((leadingSet m X).ncard:ℝ) ≤
      (J '' primitivePoints m).ncard * (36*X/Real.sqrt m) := by
  classical
  let D := J '' primitivePoints m
  have hf : D.Finite := (modular_J.finite_points m).subset
    (image_mono (primitivePoints_subset m))
  letI := hf.fintype
  let T (u : D) := leadingClass m X u
  have hb (u : D) : (T u).Finite ∧ ((T u).ncard:ℝ) ≤ 36*X/Real.sqrt m := by
    obtain ⟨w,hw,hu⟩ := u.property
    let v : ℍ := ⟨w,points_upper (primitivePoints_subset m hw)⟩
    obtain ⟨g,hg⟩ := ModularGroup.exists_smul_mem_fd v
    let z := g • v
    have he : J z = J w := modular_J.action g v
    have hz := primitivePoints_map (σ:=RingEquiv.refl _) hw z.im_pos he.symm
    unfold T
    rw [←hu,←he]
    exact leadingClass_bound hm hX z hg (primitivePoints_subset m hz)
  have hs : leadingSet m X ⊆ ⋃ u, T u := by
    rintro n ⟨hn,hn',b,c,he,hp⟩
    have ht := root_equation hm (Int.natCast_pos.mpr hn) he
    let w := formRoot m n b
    have hw : w ∈ primitivePoints m := ⟨n,b,c,ht,hp⟩
    exact mem_iUnion.mpr ⟨⟨J w,w,hw,rfl⟩,hn',w,b,c,ht,hp,rfl⟩
  have hv := finite_iUnion fun u => (hb u).1
  refine ⟨hv.subset hs,?_⟩
  calc
    _ ≤ ∑ u, ((T u).ncard:ℝ) := by
      exact_mod_cast (ncard_le_ncard hs hv).trans (ncard_iUnion_le_of_fintype T)
    _ ≤ ∑ _ : D, 36*X/Real.sqrt m := Finset.sum_le_sum fun u _ => (hb u).2
    _ = _ := by simp [← Nat.card_eq_fintype_card,D]

end
end ZilberPink.Legendre.CM

/-!
# Counting products of represented integers, squares and ramified parts

The contribution from small boxes is controlled by requiring
`m² ≤ N`. All estimates hold for nonfundamental discriminants.
-/

namespace ZilberPink.Legendre.CM

open Delta Set
noncomputable section

private theorem reciprocal_squares (k : ℕ) :
    (∑ i : Fin k, 1/((i.val:ℝ)+1)^2) ≤ 2 - 2/((k:ℝ)+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,Nat.cast_succ]
    have h : 1/((k:ℝ)+1)^2 ≤ 2/(k+1) - 2/(k+1+1) := by
      field_simp
      linarith [Nat.cast_nonneg (α:=ℝ) k]
    linarith only [h,ih]

def representedProduct (m n : ℕ) : Prop :=
  ∃ a b c : ℕ, c ∣ 8*m ∧ n = a*b^2*c ∧
    ∃ u v : ℤ, 4*(a:ℤ)*v-u^2 = m ∧ Primitive a u v

theorem represented_count {m N : ℕ} (hm : 0 < m) (hN : m^2 ≤ N) (S : Finset ℕ)
    (h : ∀ n ∈ S, 0 < n ∧ n ≤ N ∧ representedProduct m n) :
    (S.card:ℝ) ≤ (8*m).divisors.card * (J '' primitivePoints m).ncard * 108*(N/Real.sqrt m) := by
  let X (i : Fin N.sqrt) := (m:ℝ) + N / ((i.val:ℝ)+1)^2
  let D := (8*m).divisors
  let V := (J '' primitivePoints m).ncard
  let f (i : Fin N.sqrt) (u : ℕ × ℕ) := u.1*(i.val+1)^2*u.2
  let U (i : Fin N.sqrt) := (leadingSet m (X i)) ×ˢ (D : Set ℕ)
  let T (i : Fin N.sqrt) := f i '' U i
  have hx (i : Fin N.sqrt) : (m:ℝ) ≤ X i := le_add_of_nonneg_right (by positivity)
  have hu (i : Fin N.sqrt) : (U i).Finite := (leadingSet_bound hm (hx i)).1.prod D.finite_toSet
  have hf : (⋃ i,T i).Finite := finite_iUnion (fun i => (hu i).image _)
  have hs : (S : Set ℕ) ⊆ ⋃ i, T i := by
    intro n hn
    obtain ⟨hn,hn',a,b,c,hc,he,u,v,he',hp⟩ := h n hn
    have ha : 0 < a := by contrapose! hn; simp [he,Nat.eq_zero_of_le_zero hn]
    have hb : 0 < b := by contrapose! hn; simp [he,Nat.eq_zero_of_le_zero hn]
    have hc' : 0 < c := by contrapose! hn; simp [he,Nat.eq_zero_of_le_zero hn]
    have hl : a*b^2 ≤ N := (Nat.le_mul_of_pos_right _ hc').trans (he ▸ hn')
    have hh := Nat.le_sqrt'.mpr ((Nat.le_mul_of_pos_left (b^2) ha).trans hl)
    let i : Fin N.sqrt := ⟨b-1,by omega⟩
    have hi : i.val+1 = b := Nat.sub_add_cancel hb
    have ht : (a:ℝ) ≤ X i := by
      unfold X
      apply le_trans _ (le_add_of_nonneg_left (Nat.cast_nonneg m))
      rw [le_div_iff₀ (by positivity),←Nat.cast_add_one,hi]
      exact_mod_cast hl
    exact mem_iUnion.mpr ⟨i,(a,c),⟨⟨ha,ht,u,v,he',hp⟩,Nat.mem_divisors.mpr ⟨hc,by positivity⟩⟩,
      by simp only [f,hi,he]⟩
  have ht (i : Fin N.sqrt) : ((T i).ncard:ℝ) ≤ ((D.card:ℝ)*V*36/Real.sqrt m) * X i := by
    have hl := (leadingSet_bound hm (hx i)).2
    have hv : (T i).ncard ≤ (leadingSet m (X i)).ncard * D.card := by
      simpa only [T,U,ncard_prod,ncard_coe_finset] using ncard_image_le (f:=f i) (hu i)
    calc
      _ ≤ ((leadingSet m (X i)).ncard:ℝ)*D.card := by exact_mod_cast hv
      _ ≤ _ := by
        rw [show ((D.card:ℝ)*V*36/Real.sqrt m)*X i = (V:ℝ)*(36*X i/Real.sqrt m)*D.card by ring]
        exact mul_le_mul_of_nonneg_right hl (by positivity)
  have hb : (∑ i,X i) ≤ 3*(N:ℝ) := by
    have hl := Nat.le_sqrt'.mpr hN
    have hv : (N.sqrt:ℝ)*m ≤ N := by
      exact_mod_cast (Nat.mul_le_mul_left N.sqrt hl).trans (Nat.sqrt_le N)
    have hr : (∑ i : Fin N.sqrt, 1/((i.val:ℝ)+1)^2) ≤ 2 :=
      (reciprocal_squares _).trans (sub_le_self _ (by positivity))
    have ha := mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (α:=ℝ) N)
    simp only [X,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,div_eq_mul_inv,←Finset.mul_sum]
    simp only [one_div] at ha
    linarith only [ha,hv]
  calc
    _ ≤ ∑ i, ((T i).ncard:ℝ) := by
      have hl := (ncard_le_ncard hs hf).trans (ncard_iUnion_le_of_fintype T)
      rw [ncard_coe_finset] at hl
      exact_mod_cast hl
    _ ≤ ∑ i, ((D.card:ℝ)*V*36/Real.sqrt m) * X i := Finset.sum_le_sum (fun i _ => ht i)
    _ ≤ ((D.card:ℝ)*V*36/Real.sqrt m)*(3*N) := by
      rw [←Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by unfold D V;ring

end
end ZilberPink.Legendre.CM

/-!
# A sieve bound from primitive quadratic forms

Estimate the summatory divisor weight at any polynomial cutoff
between the square of the discriminant and a fixed upper power.
The coefficient and the number of parts supported on primes dividing twice the discriminant cost only
an arbitrarily small positive power of the discriminant.
-/

namespace ZilberPink.Legendre.CM

open Delta Set Finset
noncomputable section

private theorem small_divisors (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ m n : ℕ, 0 < m → n ≤ (8*m)^(k+1) →
      (n.divisors.card:ℝ) ≤ C*(m:ℝ)^ε := by
  let e := ε/(k+1)
  obtain ⟨C,hC,h⟩ := divisor_bound e (by unfold e;positivity)
  have hp : 1 ≤ (8:ℝ)^ε := Real.one_le_rpow (by norm_num) hε.le
  refine ⟨C*8^ε,hp.trans (le_mul_of_one_le_left (by positivity) hC),fun m n hm hn => ?_⟩
  have hu : (n:ℝ) ≤ (8*m)^(k+1) := by exact_mod_cast hn
  calc
    _ ≤ C*(n:ℝ)^e := h n
    _ ≤ C*((8*(m:ℝ))^(k+1))^e := by gcongr
    _ = _ := by
      rw [←Real.rpow_natCast_mul (by positivity),show ((k+1:ℕ):ℝ)*e = ε by
        unfold e;push_cast;field_simp,Real.mul_rpow (by norm_num) (by positivity),mul_assoc]

/-- The input weight is bounded above by the divisor function.
Only positive coefficients need to admit the decomposition. -/
theorem represented_mass (k : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ A : ℝ, 0 < A ∧ ∀ (m N : ℕ) (a : ℕ → ℝ),
      0 < m → m^2 ≤ N → N ≤ (8*m)^k →
      (∀ n, 0 < n → a n ≤ n.divisors.card) →
      (∀ n, 0 < n → 0 < a n → representedProduct m n) →
      (∑ n ∈ Finset.Icc 1 N, a n) ≤
        A * (m:ℝ)^ε * (J '' primitivePoints m).ncard * (N/Real.sqrt m) := by
  obtain ⟨C,hC,h⟩ := small_divisors k (ε/2) (by positivity)
  refine ⟨C^2*108,by positivity,fun m N a hm hN hN' ha hr => ?_⟩
  have hq : 1 ≤ 8*m := by omega
  let H := C * (m:ℝ)^(ε/2)
  have hh : 0 ≤ H := by unfold H;positivity
  have ht (n : ℕ) (hn : n ≤ N) : (n.divisors.card:ℝ) ≤ H :=
    h m n hm (hn.trans (hN'.trans (pow_le_pow_right₀ hq (by omega))))
  have hd : ((8*m).divisors.card:ℝ) ≤ H :=
    h m _ hm (le_self_pow₀ hq (by omega))
  let S := (Finset.Icc 1 N).filter fun n => 0 < a n
  have hs := represented_count hm hN S (by
    intro n hn
    obtain ⟨hn,hp⟩ := Finset.mem_filter.mp hn
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hn
    exact ⟨hl,hu,hr _ hl hp⟩)
  calc
    _ ≤ ∑ n ∈ Finset.Icc 1 N, if 0 < a n then H else 0 := by
      refine sum_le_sum fun n hn => ?_
      split_ifs with hp
      · exact (ha n (Finset.mem_Icc.mp hn).1).trans (ht _ (Finset.mem_Icc.mp hn).2)
      exact le_of_not_gt hp
    _ = (S.card:ℝ)*H := by rw [←sum_filter,sum_const,nsmul_eq_mul]
    _ ≤ ((8*m).divisors.card * (J '' primitivePoints m).ncard * 108 * (N/Real.sqrt m)) * H :=
      mul_le_mul_of_nonneg_right hs hh
    _ ≤ (H * (J '' primitivePoints m).ncard * 108 * (N/Real.sqrt m)) * H := by gcongr
    _ = _ := by
      have he : (m:ℝ)^ε = ((m:ℝ)^(ε/2))^2 := by
        rw [←Real.rpow_mul_natCast (by positivity),Nat.cast_ofNat];congr 1;ring
      unfold H
      rw [he]
      ring

end
end ZilberPink.Legendre.CM
