import ZilberPink.LegendreAutValues
import ZilberPink.ModularOrbits.Indices
import ZilberPink.ModularOrbits.Witnesses
import ZilberPink.QuadraticSum.Divisors

/-!
# The cusp tail of a Hecke correspondence

For fixed source period and determinant, the bottom row of an
integral matrix determines its top row up to a multiple of the
primitive bottom row. Only the residue of that multiple modulo the
content matters for the modular invariant. Add the residue to the
first bottom entry, which is divisible by the content.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open CM Set
open scoped UpperHalfPlane MatrixGroups
noncomputable section

private def content (A : MatZ) := (A 1 0).gcd (A 1 1)

private def bezoutTop (A : MatZ) :=
  A 0 0 * (A 1 0).gcdA (A 1 1) + A 0 1 * (A 1 0).gcdB (A 1 1)

private def code (A : MatZ) : ℕ × ℤ × ℤ :=
  (content A, A 1 0 + bezoutTop A % (content A:ℤ), A 1 1)

private theorem content_dvd (A : MatZ) : (content A:ℤ) ∣ A.det := by
  rw [Matrix.det_fin_two]
  exact dvd_sub ((Int.gcd_dvd_right _ _).mul_left _) ((Int.gcd_dvd_left _ _).mul_left _)

private theorem content_pos {A : MatZ} (hA : 0 < A.det) : 0 < content A := by
  have hd := content_dvd A
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn,Nat.cast_zero,zero_dvd_iff] at hd
  exact hA.ne' hd

private theorem same_code {A B : MatZ} (hA : 0 < A.det) (hd : B.det = A.det) (h : code B = code A)
    {z : ℂ} (hz : 0 < z.im) : Delta.J (frac B z) = Delta.J (frac A z) := by
  let g : ℤ := content A
  have hg : g ≠ 0 := (Int.natCast_pos.mpr (content_pos hA)).ne'
  have he : content B = content A := congrArg Prod.fst h
  have hv : B 1 1 = A 1 1 := congrArg (fun p => p.2.2) h
  have hh : B 1 0 + bezoutTop B % g = A 1 0 + bezoutTop A % g := by
    simpa only [code,he] using congrArg (fun p => p.2.1) h
  have hc : g ∣ A 1 0 := Int.gcd_dvd_left _ _
  have hc' : g ∣ B 1 0 := by
    unfold g
    rw [←he]
    exact Int.gcd_dvd_left _ _
  have hr : bezoutTop B % g = bezoutTop A % g := by
    have ht := congrArg (fun n : ℤ => n % g) hh
    dsimp only at ht
    rw [Int.add_emod,Int.emod_eq_zero_of_dvd hc',zero_add,Int.emod_emod,Int.emod_emod,
      Int.add_emod,Int.emod_eq_zero_of_dvd hc,zero_add,Int.emod_emod,Int.emod_emod] at ht
    exact ht
  have hu : B 1 0 = A 1 0 := by linarith
  let t := bezoutTop B / g - bezoutTop A / g
  have ht : bezoutTop B - bezoutTop A = g*t := by
    unfold t
    linear_combination hr - Int.emod_add_mul_ediv (bezoutTop B) g + Int.emod_add_mul_ediv (bezoutTop A) g
  let p := (A 1 0).gcdA (A 1 1)
  let q := (A 1 0).gcdB (A 1 1)
  have hp : g = A 1 0*p + A 1 1*q := Int.gcd_eq_gcd_ab _ _
  unfold bezoutTop at ht
  rw [hu,hv] at ht
  change (B 0 0*p+B 0 1*q) - (A 0 0*p+A 0 1*q) = g*t at ht
  rw [Matrix.det_fin_two,Matrix.det_fin_two,hu,hv] at hd
  have ha : B 0 0 = A 0 0 + t*A 1 0 := by
    apply mul_left_cancel₀ hg
    linear_combination (B 0 0 - A 0 0)*hp + A 1 0*ht + q*hd
  have hb : B 0 1 = A 0 1 + t*A 1 1 := by
    apply mul_left_cancel₀ hg
    linear_combination (B 0 1 - A 0 1)*hp + A 1 1*ht - p*hd
  let M : SL(2,ℤ) := ⟨!![1,t;0,1],by simp [Matrix.det_fin_two]⟩
  have hm : B = (M:MatZ)*A := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M,Matrix.mul_apply,Fin.sum_univ_two,ha,hb,hu,hv]
  rw [hm,Delta.modular_J.frac_mul M hA hz]

open private box mem_box card_box from ZilberPink.QuadraticSum.Count

private theorem code_bound {A : MatZ} {n : ℕ} (hn : 0 < n) (he : A.det = n) {R : ℝ}
    (hc : |(A 1 0:ℝ)| ≤ R) (hd : |(A 1 1:ℝ)| ≤ R) :
    1 ≤ R ∧ code A ∈ n.divisors ×ˢ (box (2*R) ×ˢ box R) := by
  have hA : 0 < A.det := he.symm ▸ Nat.cast_pos.mpr hn
  have hp := content_pos hA
  have hv : content A ∣ n := by
    have ht := content_dvd A
    rw [he] at ht
    exact_mod_cast ht
  have hg : (content A:ℝ) ≤ R := by
    have ht (d : ℤ) (h : d ≠ 0) (h' : (content A:ℤ) ∣ d) : (content A:ℝ) ≤ |(d:ℝ)| := by
      have hl : (content A:ℤ) ≤ |d| := Int.le_of_dvd (abs_pos.mpr h) (by
        rcases abs_choice d with hh | hh
        · rwa [hh]
        rwa [hh,dvd_neg])
      exact_mod_cast hl
    by_cases hh : A 1 0 = 0
    · have hh' : A 1 1 ≠ 0 := fun e => by simp [Matrix.det_fin_two,hh,e] at hA
      exact (ht _ hh' (Int.gcd_dvd_right _ _)).trans hd
    exact (ht _ hh (Int.gcd_dvd_left _ _)).trans hc
  have hl : |(↑(bezoutTop A % (content A:ℤ)):ℝ)| ≤ R := by
    have hh : |bezoutTop A % (content A:ℤ)| ≤ (content A:ℤ) := by
      rw [abs_of_nonneg (Int.emod_nonneg _ (by positivity))]
      exact (Int.emod_lt_of_pos _ (by positivity)).le
    exact (show |(↑(bezoutTop A % (content A:ℤ)):ℝ)| ≤ content A by exact_mod_cast hh).trans hg
  refine ⟨(Nat.one_le_cast.mpr hp).trans hg,Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hv,hn.ne'⟩,
    Finset.mem_product.mpr ⟨mem_box ?_,mem_box hd⟩⟩⟩
  simp only [code,Int.cast_add]
  exact (abs_add_le _ _).trans ((add_le_add hc hl).trans_eq (by ring))

private theorem log_upper_reduced :
    ∃ L : ℝ, 0 < L ∧ ∀ z : ℍ, z ∈ ModularGroup.fd → Real.log (max 1 ‖Delta.J z + 768‖) ≤ L*z.im := by
  obtain ⟨B,hB,h,_⟩ := Delta.estimate_domain 768
  refine ⟨2*(Real.pi+B),by positivity,fun z hz => ?_⟩
  have hi : 1 ≤ 2*z.im := by
    nlinarith [ModularGroup.three_le_four_mul_im_sq_of_mem_fd hz,z.im_pos]
  rw [Real.log_le_iff_le_exp (by positivity)]
  apply max_le (Real.one_le_exp (by positivity))
  calc
    _ ≤ Real.exp (2*Real.pi*z.im)+B := h z hz
    _ ≤ Real.exp (2*Real.pi*z.im)*(1+B) := by
      linarith [le_mul_of_one_le_left hB (Real.one_le_exp (show 0 ≤ 2*Real.pi*z.im by positivity))]
    _ ≤ _ := by
      rw [show 2*(Real.pi+B)*z.im = 2*Real.pi*z.im+B*(2*z.im) by ring,Real.exp_add]
      gcongr
      linarith [Real.add_one_le_exp (B*(2*z.im)),le_mul_of_one_le_right hB hi]

/-- Classical modular invariants in a determinant correspondence
above a given archimedean logarithmic cutoff. -/
def invariantTail (a : ℂ) (n : ℕ) (T : ℝ) : Set ℂ :=
  {w | Correspondence n a w ∧ T ≤ Real.log (max 1 ‖w‖)}

private theorem period_of_invariant (w : ℂ) :
    ∃ z : ℍ, z ∈ ModularGroup.fd ∧ Delta.J z + 768 = w := by
  obtain ⟨x,hx,hx',rfl⟩ := exists_jInvariant w
  exact exists_fundamental_period (by simp [twice,hx,hx'])

open private row_entries from ZilberPink.ModularOrbits.Witnesses

theorem invariantTail_bound (a : ℂ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {T : ℝ}, 0 < n → 0 < T →
      (invariantTail a n T).Finite ∧ ((invariantTail a n T).ncard:ℝ) ≤ C*n.divisors.card*n/T := by
  classical
  obtain ⟨z,hz,he⟩ := period_of_invariant a
  obtain ⟨L,hL,hlog⟩ := log_upper_reduced
  refine ⟨72*L*z.im,by positivity,fun {n T} hn ht => ?_⟩
  let R := 2*Real.sqrt (L*n*z.im/T)
  let P := n.divisors ×ˢ (box (2*R) ×ˢ box R)
  let D := invariantTail a n T
  have hA (w : ℂ) (hw : w ∈ D) : ∃ A : MatZ, A.det = n ∧ Delta.J (frac A z) + 768 = w ∧
      1 ≤ R ∧ code A ∈ P := by
    obtain ⟨u,hu,hj⟩ := period_of_invariant w
    have hm : Correspondence n (Delta.J z+768) (Delta.J u+768) := by rw [he,hj];exact hw.1
    obtain ⟨A,ha,hf⟩ := (correspondence_iff_frac hn z.im_pos u.im_pos).mp hm
    have hp : 0 < A.det := ha.symm ▸ Nat.cast_pos.mpr hn
    have hT : T ≤ L*u.im := hw.2.trans (hj ▸ hlog u hu)
    have hh : u.im * ‖row A z 1‖^2 = (n:ℝ)*z.im := by
      have hi := frac_im A z
      rw [hf,ha,Int.cast_natCast,←Complex.sq_norm] at hi
      exact (eq_div_iff (pow_ne_zero _ (norm_ne_zero_iff.mpr (row_ne hp z.im_pos)))).mp hi
    have hb : 2 * ‖row A z 1‖ ≤ R := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
      rw [le_div_iff₀ ht,mul_comm,mul_assoc,←hh,←mul_assoc]
      exact mul_le_mul_of_nonneg_right hT (sq_nonneg _)
    obtain ⟨hc,hd⟩ := row_entries hz A 1
    exact ⟨A,ha,by rw [hf,hj],code_bound hn ha (hc.trans hb) (hd.trans hb)⟩
  choose! A hd hj hr hp using hA
  let f := code ∘ A
  have hf : f '' D ⊆ (P : Set _) := image_subset_iff.mpr hp
  have hi : InjOn f D := by
    intro v hv w hw heq
    have ha : 0 < (A w).det := (hd _ hw).symm ▸ Nat.cast_pos.mpr hn
    rw [←hj _ hv,←hj _ hw,same_code ha ((hd _ hv).trans (hd _ hw).symm) heq z.im_pos]
  refine ⟨(P.finite_toSet.subset hf).of_finite_image hi,?_⟩
  rcases D.eq_empty_or_nonempty with hh | ⟨u,hu⟩
  · change (D.ncard:ℝ) ≤ _
    rw [hh,ncard_empty,Nat.cast_zero]
    positivity
  have hR := hr u hu
  have hg := ncard_le_ncard hf P.finite_toSet
  rw [hi.ncard_image,ncard_coe_finset,show P.card = _ from Finset.card_product _ _,Finset.card_product] at hg
  calc
    _ ≤ (n.divisors.card:ℝ)*((box (2*R)).card*(box R).card:ℝ) := by exact_mod_cast hg
    _ ≤ (n.divisors.card:ℝ)*(3*(2*R)*(3*R)) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul (card_box (by linarith)) (card_box hR)
        (by positivity) (by positivity)) (by positivity)
    _ = (n.divisors.card:ℝ)*72*(Real.sqrt (L*n*z.im/T))^2 := by unfold R;ring
    _ = _ := by rw [Real.sq_sqrt (by positivity)];ring

/-- A Hecke sphere of exact minimum determinant, truncated to its cusp tail. -/
def matchTail (x : ℂ) (n : ℕ) (T : ℝ) : Set ℂ :=
  {y | y ∉ twice ∧ matchIndex y x = n ∧ T ≤ Real.log (max 1 ‖jInvariant y‖)}

private theorem parameter_preimage_bound {E : Set ℂ} (hf : E.Finite) :
    {y | y ∉ twice ∧ jInvariant y ∈ E}.Finite ∧
      {y | y ∉ twice ∧ jInvariant y ∈ E}.ncard ≤ 6 * E.ncard := by
  classical
  letI := hf.fintype
  choose x hx hx' he using fun u : E => exists_jInvariant u.val
  let F (u : E) : Finset ℂ := {x u,S (x u),T (x u),S (T (x u)),T (S (x u)),S (T (S (x u)))}
  have hh : {y | y ∉ twice ∧ jInvariant y ∈ E} ⊆ ⋃ u, (F u : Set ℂ) := by
    rintro y ⟨hy,hu⟩
    have ht : y ≠ 0 ∧ y ≠ 1 := by simpa [twice] using hy
    let u : E := ⟨_,hu⟩
    refine mem_iUnion.mpr ⟨u,?_⟩
    simpa only [F,Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] using
      jInvariant_fiber (hx u) (hx' u) ht.1 ht.2 (he u).symm
  have hF := finite_iUnion fun u => (F u).finite_toSet
  refine ⟨hF.subset hh,(ncard_le_ncard hh hF).trans ((ncard_iUnion_le_of_fintype _).trans ?_)⟩
  calc
    _ ≤ ∑ _ : E, 6 := Finset.sum_le_sum fun u _ => by
      rw [ncard_coe_finset]
      exact Finset.card_le_six
    _ = _ := by simp [←Nat.card_eq_fintype_card,mul_comm]

/-- Tail of the full determinant correspondence over a classical
invariant. The source may be transcendental. -/
def parameterTail (a : ℂ) (n : ℕ) (T : ℝ) : Set ℂ :=
  {y | y ∉ twice ∧ jInvariant y ∈ invariantTail a n T}

theorem parameterTail_bound (a : ℂ) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {T : ℝ}, 0 < n → 0 < T →
      (parameterTail a n T).Finite ∧ ((parameterTail a n T).ncard:ℝ) ≤ C*(n:ℝ)^(1+ε)/T := by
  obtain ⟨A,hA,ha⟩ := invariantTail_bound a
  obtain ⟨B,hB,hb⟩ := divisor_bound ε hε
  refine ⟨6*A*B,by positivity,fun {n T} hn ht => ?_⟩
  let E := invariantTail a n T
  obtain ⟨hf,he⟩ := ha hn ht
  obtain ⟨hv,hv'⟩ := parameter_preimage_bound hf
  refine ⟨hv,?_⟩
  calc
    _ ≤ 6*(E.ncard:ℝ) := by exact_mod_cast hv'
    _ ≤ 6*(A*n.divisors.card*n/T) := mul_le_mul_of_nonneg_left he (by norm_num)
    _ ≤ 6*(A*(B*(n:ℝ)^ε)*n/T) := by gcongr;exact hb n
    _ = _ := by rw [Real.rpow_add (by positivity),Real.rpow_one];ring

theorem matchTail_bound {x : ℂ} (hx : x ∉ twice) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {T : ℝ}, 0 < n → 0 < T →
      (matchTail x n T).Finite ∧ ((matchTail x n T).ncard:ℝ) ≤ C*(n:ℝ)^(1+ε)/T := by
  obtain ⟨C,hC,h⟩ := parameterTail_bound (jInvariant x) ε hε
  refine ⟨C,hC,fun {n T} hn ht => ?_⟩
  obtain ⟨hf,hb⟩ := h hn ht
  have hsub : matchTail x n T ⊆ parameterTail (jInvariant x) n T := by
    rintro y ⟨hy,hidx,hlog⟩
    have hm := (matchIndex_pos_iff hy hx).mp (hidx.symm ▸ hn)
    have hc := (matchIndex_spec hy hx hm).2
    rw [hidx] at hc
    exact ⟨hy,Node.correspondence_symm hn hc,hlog⟩
  exact ⟨hf.subset hsub,(Nat.cast_le.mpr (ncard_le_ncard hsub hf)).trans hb⟩

/-- The exceptional size is at most a prescribed multiple of the
determinant, with a common cutoff for finitely many sources. -/
theorem parameterTail_fraction (F : Finset ℂ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ a ∈ F, ∀ {n : ℕ} {T : ℝ}, 0 < n → B*(n:ℝ)^ε ≤ T →
      (parameterTail a n T).Finite ∧ ((parameterTail a n T).ncard:ℝ) ≤ δ*n := by
  choose C hC h using fun a : F => parameterTail_bound a.val ε hε
  obtain ⟨A,hA⟩ := Finite.exists_le C
  let B := max 1 (A/δ)
  have hB : 1 ≤ B := le_max_left ..
  refine ⟨B,hB,fun a ha {n T} hn hT => ?_⟩
  let i : F := ⟨a,ha⟩
  have ht : 0 < T := lt_of_lt_of_le (by positivity) hT
  have hc : C i ≤ B*δ := (hA i).trans ((div_le_iff₀ hδ).mp (le_max_right ..))
  obtain ⟨hf,hb⟩ := h i hn ht
  refine ⟨hf,hb.trans ((div_le_iff₀ ht).mpr ?_)⟩
  calc
    _ ≤ B*δ*(n:ℝ)^(1+ε) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (δ*n)*(B*(n:ℝ)^ε) := by rw [Real.rpow_add (by positivity),Real.rpow_one];ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hT (by positivity)

end
end ZilberPink.Legendre.IsogenyHeight

/-!
## Transcendental sources of Hecke orbits

The minimum Hecke determinant is bounded linearly by the number of
conjugates fixing the prescribed constants. This bounds pairwise
indices quadratically and controls the fraction of an orbit high
in the cusp. No Weil height is assigned to transcendental values.
-/

namespace ZilberPink.Legendre.HeckeExcess.TranscendentalAnchor

open Set ConjugateCount
open IsogenyHeight
noncomputable section

variable {A S : Finset ℂ} {x y a : ℂ}

/-- A valid parameter matched to one of the prescribed sources. -/
def Eligible (A : Finset ℂ) (x : ℂ) : Prop :=
  x ∉ twice ∧ ∃ a ∈ A, PeriodMatch a x

private def fiber (a : ℂ) (n : ℕ) : Set ℂ :=
  {x | x ∉ twice ∧ CM.Correspondence n (jInvariant a) (jInvariant x)}

private theorem finite_fiber (ha : a ∉ twice) {n : ℕ} (hn : 0 < n) : (fiber a n).Finite := by
  classical
  obtain ⟨z,_,he⟩ := exists_fundamental_period ha
  let F := CM.heckeValues n z
  apply (F.toFinset.finite_toSet.biUnion fun u _ => finite_jInvariant_fiber (u+768)).subset
  rintro x ⟨hx,hc⟩
  obtain ⟨w,_,hw⟩ := exists_fundamental_period hx
  rw [←he,←hw,CM.correspondence_iff_frac hn z.im_pos w.im_pos] at hc
  obtain ⟨M,hM,h⟩ := hc
  have hh := (CM.mem_heckeValues hn z.im_pos).mpr ⟨M,hM,congrArg Delta.J h⟩
  have ht : x ≠ 0 ∧ x ≠ 1 := by simpa [twice] using hx
  exact mem_iUnion₂.mpr ⟨Delta.J w,Multiset.mem_toFinset.mpr hh,ht.1,ht.2,hw.symm⟩

private theorem orbit_subset (ha : a ∈ S) {n : ℕ} (hn : 0 < n) (hx : x ∈ fiber a n) :
    scalarOrbit S x ⊆ fiber a n := by
  rintro _ ⟨σ,hσ,rfl⟩
  refine ⟨?_,?_⟩
  · simpa [twice] using hx.1
  have hc := hx.2.map hn σ
  rwa [map_jInvariant,map_jInvariant,hσ _ ha] at hc

variable (hA : ∀ a ∈ A, a ∉ twice ∧ ¬ IsAlgebraic ℚ a) (hS : A ⊆ S)
include hA

theorem transcendental (hx : Eligible A x) : ¬ IsAlgebraic ℚ x := by
  obtain ⟨hx,a,ha,hm⟩ := hx
  exact mt (hm.algebraic_iff (hA _ ha).1 hx).mpr (hA _ ha).2

include hS

theorem finite_orbit (hx : Eligible A x) : (scalarOrbit S x).Finite := by
  obtain ⟨hx,a,ha,hm⟩ := hx
  obtain ⟨hn,hc⟩ := matchIndex_spec (hA _ ha).1 hx hm
  exact (finite_fiber (hA _ ha).1 hn).subset (orbit_subset (hS ha) hn ⟨hx,hc⟩)

theorem anchor_index :
    ∃ N : ℕ, 0 < N ∧ ∀ a ∈ A, ∀ {x}, x ∉ twice → PeriodMatch a x →
      matchIndex a x ≤ N * (scalarOrbit S x).ncard := by
  let K (a : A) := IntermediateField.adjoin ℚ {jInvariant a.val}
  choose n hn using fun a : A => scalarOrbit_retained (K a) S
  obtain ⟨N,hN⟩ := Finite.exists_le n
  refine ⟨N+1,by omega,fun a ha {x} hx hm => ?_⟩
  let i : A := ⟨a,ha⟩
  have hf := finite_orbit hA hS ⟨hx,a,ha,hm⟩
  have hu := hA a ha
  have hk : IsAlgebraic (K i) x := algebraic_of_match hu.1 hx hm (IntermediateField.subset_adjoin ℚ _ rfl)
  calc
    _ ≤ (scalarOrbit (K i) x).ncard := matchIndex_le_orbit hu.1 hx hm hu.2
    _ ≤ n i * (scalarOrbit ((K i : Set ℂ) ∪ S) x).ncard := hn i _ hk
    _ ≤ _ := Nat.mul_le_mul ((hN i).trans (Nat.le_succ _)) (ncard_le_ncard (scalarOrbit_anti subset_union_right _) hf)

theorem finite_bounded (D : ℕ) : {x | Eligible A x ∧ (scalarOrbit S x).ncard ≤ D}.Finite := by
  obtain ⟨N,_,h⟩ := anchor_index hA hS
  apply (A.finite_toSet.biUnion fun a ha => (finite_Icc 1 (N*D)).biUnion
    fun n hn => finite_fiber (hA a ha).1 hn.1).subset
  rintro x ⟨⟨hx,a,ha,hm⟩,hd⟩
  obtain ⟨hn,hc⟩ := matchIndex_spec (hA a ha).1 hx hm
  have hb := (h a ha hx hm).trans (Nat.mul_le_mul_left N hd)
  exact mem_iUnion₂.mpr ⟨a,ha,mem_iUnion₂.mpr ⟨_,⟨hn,hb⟩,hx,hc⟩⟩

theorem indices :
    ∃ C e : ℕ, ∀ (D : ℕ) {x y}, Eligible A x → Eligible A y →
      (scalarOrbit S x).ncard ≤ D → (scalarOrbit S y).ncard ≤ D → matchIndex x y ≤ C*D^e := by
  obtain ⟨N,_,h⟩ := anchor_index hA hS
  obtain ⟨M,hM⟩ := Finite.exists_le (fun p : A × A => matchIndex p.1.val p.2.val)
  refine ⟨N^2*M,2,?_⟩
  rintro D x y ⟨hx,a,ha,hax⟩ ⟨hy,b,hb,hby⟩ hd he
  have hu := (h a ha hx hax).trans (Nat.mul_le_mul_left N hd)
  have hv := (h b hb hy hby).trans (Nat.mul_le_mul_left N he)
  exact ((anchored_index (matchIndex_spec (hA a ha).1 hx hax).1 (matchIndex_spec (hA b hb).1 hy hby).1).trans
    (Nat.mul_le_mul (Nat.mul_le_mul hu (hM (⟨a,ha⟩,⟨b,hb⟩))) hv)).trans_eq (by ring)

theorem tail {ε : ℝ} (he : 0 < ε) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : ℕ) {x}, Eligible A x → (scalarOrbit S x).ncard ≤ D →
      (scalarOrbit S x ∩ {z | C*(D:ℝ)^ε < Real.log (max 1 ‖jInvariant z‖)}).ncard * r ≤
        (scalarOrbit S x).ncard := by
  classical
  obtain ⟨N,hN,h⟩ := anchor_index hA hS
  let δ := ((N:ℝ)*(r+1))⁻¹
  have hδ : 0 < δ := by positivity
  obtain ⟨B,hB,hb⟩ := parameterTail_fraction (A.image jInvariant) he hδ
  refine ⟨B*(N:ℝ)^ε,by positivity,?_⟩
  rintro D x ⟨hx,a,ha,hm⟩ hd
  let n := matchIndex a x
  let L := B*(N:ℝ)^ε*(D:ℝ)^ε
  let F := scalarOrbit S x
  let E := F ∩ {z | L < Real.log (max 1 ‖jInvariant z‖)}
  obtain ⟨hn,hc⟩ := matchIndex_spec (hA a ha).1 hx hm
  have hi : n ≤ N * F.ncard := h a ha hx hm
  have hT : B*(n:ℝ)^ε ≤ L := by
    have ht : (n:ℝ) ≤ (N:ℝ)*D := by exact_mod_cast hi.trans (Nat.mul_le_mul_left N hd)
    unfold L
    rw [mul_assoc,←Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ht he.le) (by linarith)
  obtain ⟨hf,hf'⟩ := hb _ (Finset.mem_image_of_mem _ ha) hn hT
  have hs : E ⊆ parameterTail (jInvariant a) n L := by
    rintro z ⟨hz,hz'⟩
    obtain ⟨hz,hj⟩ := orbit_subset (hS ha) hn ⟨hx,hc⟩ hz
    exact ⟨hz,hj,hz'.le⟩
  have hu : (E.ncard:ℝ) ≤ δ*n := (Nat.cast_le.mpr (ncard_le_ncard hs hf)).trans hf'
  have hh : (E.ncard:ℝ)*((N:ℝ)*(r+1)) ≤ (N:ℝ)*F.ncard := by
    rw [show δ*n = (n:ℝ)/((N:ℝ)*(r+1)) from inv_mul_eq_div ..] at hu
    exact ((le_div_iff₀ (by positivity)).mp hu).trans (by exact_mod_cast hi)
  have hv : E.ncard*(N*(r+1)) ≤ N*F.ncard := by exact_mod_cast hh
  rw [mul_left_comm] at hv
  exact (Nat.mul_le_mul_left _ (Nat.le_succ r)).trans (Nat.le_of_mul_le_mul_left hv hN)

end
end ZilberPink.Legendre.HeckeExcess.TranscendentalAnchor
