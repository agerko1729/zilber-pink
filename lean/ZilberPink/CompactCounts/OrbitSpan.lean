import ZilberPink.CompactCounts.Embeddings
import ZilberPink.GapDirections

/-!
# Finitely many invariant ratios at bounded height

An algebraic scalar fixed by the stabilizer of a finite list
of complex constants has uniformly bounded degree. Northcott
therefore applies to the invariant ratios of two given rational
polynomials on algebraic tuples of bounded coordinate heights.
-/

namespace ZilberPink.ConjugateCount

open Set Coordinates Precision MvPolynomial
open scoped NumberField
noncomputable section
variable {n : ℕ}

def Fixes (S : Finset ℂ) (σ : ℂ ≃+* ℂ) : Prop := ∀ a ∈ S, σ a = a

theorem Fixes.symm {S : Finset ℂ} {σ : ℂ ≃+* ℂ} (h : Fixes S σ) : Fixes S σ.symm :=
  fun z hz => σ.injective ((σ.apply_symm_apply z).trans (h z hz).symm)

theorem Fixes.trans {S : Finset ℂ} {σ τ : ℂ ≃+* ℂ} (h : Fixes S σ) (ht : Fixes S τ) :
    Fixes S (σ.trans τ) := fun z hz => (congrArg τ (h z hz)).trans (ht z hz)

private theorem finite_fixed_height (S : Finset ℂ) (h : ℕ) :
    {z : ℂ | coordinateHeights (fun _ : Fin 1 => z) ((h:ℝ)*Real.log 2) ∧
      ∀ σ, Fixes S σ → σ z = z}.Finite := by
  classical
  obtain ⟨δ,hδ,hb⟩ := bounded_tuples S
  obtain ⟨d,hd⟩ := exists_nat_gt (1/δ)
  let D := Module.finrank ℚ Gaussian.field * d
  apply (HeightBox.finite_of_height D (h*D)).subset
  rintro z ⟨hv,hz⟩
  let v := fun _ : Fin 1 => z
  obtain ⟨E,hE,he⟩ := hb hv
  have hc : E ⊆ {v} := by
    intro u hu
    obtain ⟨_,σ,hs,rfl⟩ := he _ hu
    exact Finset.mem_singleton.mpr (funext fun _ => hz σ hs)
  have hc' : (E.card:ℝ) ≤ 1 := by
    exact_mod_cast (Finset.card_le_card hc).trans_eq (Finset.card_singleton _)
  have hr : coordinateDegree v ≤ d := Nat.cast_le.mp
    (((le_div_iff₀' hδ).mpr (hE.trans hc')).trans hd.le)
  obtain ⟨J,hJ,_,hj,hd',hh⟩ := hv.arithmeticCost
  letI := hJ
  let w : J := ⟨z,hj 0⟩
  have hd'' : Module.finrank ℚ J ≤ D := hd'.trans (Nat.mul_le_mul_left _ hr)
  refine ⟨J,inferInstance,hJ,algebraMap J ℂ,w,hd'',?_,rfl⟩
  apply (Real.log_le_log_iff (Height.mulHeight₁_pos _) (by positivity)).mp
  rw [Real.log_pow,Nat.cast_mul,← Height.logHeight₁_eq_log_mulHeight₁]
  refine (hh J le_rfl (fun _ => w) rfl 0).trans ?_
  gcongr

abbrev rationalValue (v : Vec n) : MvPolynomial (Fin n) ℚ →+* ℂ :=
  eval₂Hom (algebraMap ℚ ℂ) v

theorem rationalValue_conjugate (σ : ℂ ≃+* ℂ) (v : Vec n) (p : MvPolynomial (Fin n) ℚ) :
    rationalValue (σ ∘ v) p = σ (rationalValue v p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [rationalValue]
  | add p q hp hq => rw [map_add,map_add,map_add,hp,hq]
  | mul_X p i hp => rw [map_mul,map_mul,map_mul,hp];simp [rationalValue]

theorem rational_coeff (p : MvPolynomial (Fin n) ℚ) (e) :
    IsAlgebraic ℚ ((p.map (algebraMap ℚ ℂ)).coeff e) := by
  rw [coeff_map]
  exact isAlgebraic_algebraMap _

theorem finite_fixed_ratios (S : Finset ℂ) (P Q : MvPolynomial (Fin n) ℚ) (h : ℕ) :
    {z : ℂ | (∀ σ, Fixes S σ → σ z = z) ∧ ∃ v : Vec n,
      coordinateHeights v ((h:ℝ)*Real.log 2) ∧ rationalValue v Q ≠ 0 ∧
        z = rationalValue v P / rationalValue v Q}.Finite := by
  let p := P.map (algebraMap ℚ ℂ)
  let q := Q.map (algebraMap ℚ ℂ)
  obtain ⟨C,hC⟩ := arithmetic_ratio_cost p q
  apply (finite_fixed_height S (C*(1+h))).subset
  rintro z ⟨hs,v,hv,hn,he⟩
  have hn' : eval v q ≠ 0 := by rwa [← eval₂_eq_eval_map]
  have he' : z = eval v p / eval v q := by rwa [← eval₂_eq_eval_map,← eval₂_eq_eval_map]
  have ha : IsAlgebraic ℚ z := by
    rw [he',div_eq_mul_inv]
    exact (algebraic_eval p (rational_coeff P) (fun i => (hv i).1)).mul
      (algebraic_eval q (rational_coeff Q) (fun i => (hv i).1)).inv
  obtain ⟨J,hJ,_,hj,_,hh⟩ := hC hv.arithmeticCost hn' ha he'
  letI := hJ
  let w : J := ⟨z,hj 0⟩
  refine ⟨fun _ => ⟨ha,J,inferInstance,hJ,w,isRoot_of_eval w (minpoly.aeval ℚ z),?_⟩,hs⟩
  rw [LineApprox.absoluteHeight,div_le_iff₀ (Nat.cast_pos.mpr Module.finrank_pos),mul_right_comm]
  exact hh J le_rfl (fun _ => w) rfl 0

end
end ZilberPink.ConjugateCount

/-!
## A full rank minor on an arithmetic orbit

The dependence coefficients of the columns are unique and
therefore invariant under the stabilizer of the orbit. Cramer's
rule presents them as quotients of fixed rational polynomials
in the selected rows.
-/

namespace ZilberPink.ConjugateCount.OrbitFrame

open Set Coordinates
noncomputable section
variable {n m r : ℕ}

def orbit (S : Finset ℂ) (v : Vec n) : Set (Vec n) :=
  {u | ∃ σ : ℂ ≃+* ℂ, Fixes S σ ∧ σ ∘ v = u}

theorem orbit_self (S : Finset ℂ) (v : Vec n) : v ∈ orbit S v :=
  ⟨RingEquiv.refl ℂ,fun _ _ => rfl,rfl⟩

theorem orbit_act {S : Finset ℂ} {v u : Vec n} (hu : u ∈ orbit S v)
    {σ : ℂ ≃+* ℂ} (hs : Fixes S σ) : σ ∘ u ∈ orbit S v := by
  obtain ⟨τ,ht,rfl⟩ := hu
  exact ⟨τ.trans σ,ht.trans hs,rfl⟩

theorem orbit_finite {S : Finset ℂ} {v : Vec n} {H : ℝ}
    (hv : coordinateHeights v H) : (orbit S v).Finite := by
  obtain ⟨A,_,ha,_⟩ := tuple_embeddings hv
  refine A.finite_toSet.subset ?_
  rintro _ ⟨σ,_,rfl⟩
  exact (ha _).mpr ⟨σ,rfl⟩

private theorem columns {I : Type} (A : Matrix I (Fin m) ℂ) (s : Fin r → I) (c : Fin r → Fin m)
    (hr : A.rank = r) (hd : (A.submatrix s c).det ≠ 0) :
    ∃ b : Fin m → Vec r, ∀ t j, A t j = ∑ i, A t (c i) * b j i := by
  classical
  let b := fun j => ((A.submatrix s c)⁻¹).mulVec (A.col j ∘ s)
  refine ⟨b,fun t j => ?_⟩
  have he := MinorCorrection.mulVec_corrected A s c hr hd (Pi.single j 1)
  rw [MinorCorrection.corrected,Matrix.mulVec_sub,sub_eq_zero,MinorCorrection.correction,
    Matrix.mulVec_single_one] at he
  have hh := congrFun he t
  change A t j = dotProduct (A t) (MinorCorrection.embed c (b j)) at hh
  simpa only [MinorCorrection.embed,dotProduct_sum,dotProduct_single] using hh

def row (i : Fin r) (w : Vec (r*n)) : Vec n := fun k => w (finProdFinEquiv (i,k))

theorem continuous_row (i : Fin r) : Continuous (row (n:=n) i) :=
  continuous_pi fun _ => continuous_apply _

variable (Q : Fin m → MvPolynomial (Fin n) ℚ) (c : Fin r → Fin m)

def minor (w : Vec (r*n)) : Matrix (Fin r) (Fin r) ℂ :=
  fun i j => rationalValue (row i w) (Q (c j))

def detForm : MvPolynomial (Fin (r*n)) ℚ :=
  Matrix.det (fun i j : Fin r => MvPolynomial.rename (fun k => finProdFinEquiv (i,k)) (Q (c j)))

theorem detForm_apply (w : Vec (r*n)) : rationalValue w (detForm Q c) = (minor Q c w).det := by
  unfold detForm
  rw [RingHom.map_det]
  congr 1
  funext i j
  exact MvPolynomial.eval₂_rename ..

def Fits (b : Fin m → Vec r) (u : Vec n) : Prop :=
  ∀ j, rationalValue u (Q j) = ∑ i, rationalValue u (Q (c i)) * b j i

theorem fits_conjugate {b : Fin m → Vec r} {v : Vec n} (hb : Fits Q c b v) (σ : ℂ ≃+* ℂ) :
    Fits Q c (fun j => σ ∘ b j) (σ ∘ v) := by
  intro j
  simp only [rationalValue_conjugate,Function.comp_apply,← map_mul,← map_sum,hb j]

theorem fits_unique {b b' : Fin m → Vec r} {w : Vec (r*n)} (hd : (minor Q c w).det ≠ 0)
    (hf : ∀ i, Fits Q c b (row i w)) (hg : ∀ i, Fits Q c b' (row i w)) : b = b' := by
  funext j
  apply Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  exact funext fun i => (hf i j).symm.trans (hg i j)

theorem fits_ratio {b : Fin m → Vec r} {w : Vec (r*n)} (hd : (minor Q c w).det ≠ 0)
    (hf : ∀ i, Fits Q c b (row i w)) (j : Fin m) (i : Fin r) :
    b j i = rationalValue w (detForm Q (Function.update c i j)) / rationalValue w (detForm Q c) := by
  classical
  let M := minor Q c w
  let y := fun k => rationalValue (row k w) (Q j)
  have hy : M.mulVec (b j) = y := funext fun k => (hf k j).symm
  have hM : IsUnit M.det := isUnit_iff_ne_zero.mpr hd
  have he : M⁻¹.mulVec y = b j := by
    rw [← hy,Matrix.mulVec_mulVec,Matrix.nonsing_inv_mul _ hM,Matrix.one_mulVec]
  have hh := congrFun (M.det_smul_inv_mulVec_eq_cramer y hM) i
  rw [he,Matrix.cramer_apply] at hh
  have hu : minor Q (Function.update c i j) w = M.updateCol i y := by
    funext k l
    simp only [minor,M,Matrix.updateCol_apply,Function.update_apply]
    split <;> rfl
  rw [detForm_apply,detForm_apply,hu,eq_div_iff hd,mul_comm]
  exact hh

/-- The index lists and dependence coefficients may vary but there
are only finitely many possibilities at a fixed height bound. -/
theorem finite_coefficients (S : Finset ℂ) (h : ℕ) :
    {b : Fin m → Vec r | (∀ σ, Fixes S σ → ∀ j i, σ (b j i) = b j i) ∧
      ∃ w : Vec (r*n), coordinateHeights w ((h:ℝ)*Real.log 2) ∧
        (minor Q c w).det ≠ 0 ∧ ∀ i, Fits Q c b (row i w)}.Finite := by
  have ht (j : Fin m) (i : Fin r) := finite_fixed_ratios S
    (detForm Q (Function.update c i j)) (detForm Q c) h
  apply (Set.Finite.pi' (fun j => Set.Finite.pi' (ht j))).subset
  rintro b ⟨hb,w,hw,hd,hf⟩ j i
  exact ⟨fun σ hσ => hb σ hσ j i,w,hw,(detForm_apply Q c w).trans_ne hd,
    fits_ratio Q c hd hf j i⟩

theorem select (S : Finset ℂ) {v : Vec n} {H : ℝ} (hv : coordinateHeights v H) :
    ∃ r : Fin (m+1), ∃ (c : Fin r.val → Fin m) (b : Fin m → Vec r.val) (w : Vec (r.val*n)),
      (∀ σ, Fixes S σ → ∀ j i, σ (b j i) = b j i) ∧ coordinateHeights w H ∧
      (minor Q c w).det ≠ 0 ∧ (∀ i, row i w ∈ orbit S v) ∧ (∀ u ∈ orbit S v, Fits Q c b u) := by
  classical
  let X := orbit S v
  letI : Fintype X := (orbit_finite hv).fintype
  let A : Matrix X (Fin m) ℂ := fun u j => rationalValue u.val (Q j)
  obtain ⟨s,c,hd⟩ := MinorCorrection.exists_fullRank_minor A
  have hr : A.rank ≤ m := by simpa using A.rank_le_card_width
  obtain ⟨b,hb⟩ := columns A s c rfl hd
  have hf (u) (hu : u ∈ X) : Fits Q c b u := hb ⟨u,hu⟩
  let w : Vec (A.rank*n) := fun i => (s (finProdFinEquiv.symm i).1).val (finProdFinEquiv.symm i).2
  have he (i) : row i w = (s i).val := funext fun k => by simp only [row,w,Equiv.symm_apply_apply]
  have hi (i) : row i w ∈ X := by rw [he];exact (s i).property
  have hm : minor Q c w = A.submatrix s c := by funext i j; rw [minor,he];rfl
  have hn : (minor Q c w).det ≠ 0 := by rwa [hm]
  refine ⟨⟨A.rank,Nat.lt_succ_of_le hr⟩,c,b,w,?_,?_,hn,hi,hf⟩
  · intro σ hs j i
    have hg (u) (hu : u ∈ X) : Fits Q c (fun j => σ ∘ b j) u := by
      have ht := fits_conjugate Q c (hf _ (orbit_act hu hs.symm)) σ
      rwa [show σ ∘ σ.symm ∘ u = u from funext fun k => σ.apply_symm_apply _] at ht
    exact congrFun (congrFun (fits_unique Q c hn (fun k => hg _ (hi k)) (fun k => hf _ (hi k))) j) i
  intro k
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective k
  obtain ⟨σ,_,ht⟩ := hi i
  exact (show coordinateHeights (row i w) H from ht ▸ hv.conjugate σ) j

end
end ZilberPink.ConjugateCount.OrbitFrame

/-!
## Avoiding cancellation at a complex boundary

For fixed dependence coefficients, a linear combination of
the columns which is nonzero somewhere cannot vanish on all
the selected rows of a nonsingular minor. A compact set of
such minors gives a compact set of rows on which the original
complex polynomial is nonzero.
-/

namespace ZilberPink.ConjugateCount.OrbitFrame

open Set Coordinates MvPolynomial
noncomputable section
variable {m n r : ℕ}

theorem exists_rational_columns (p : MvPolynomial (Fin n) ℂ) :
    ∃ (m : ℕ) (Q : Fin m → MvPolynomial (Fin n) ℚ) (a : Vec m),
      ∀ v, eval v p = ∑ j, rationalValue v (Q j) * a j := by
  classical
  let e := (Fintype.equivFin p.support).symm
  let q := fun j : p.support => (monomial j.val (1:ℚ))
  refine ⟨_,q ∘ e,fun j => p.coeff (e j).val,fun v => ?_⟩
  let f := fun j : p.support => rationalValue v (q j) * p.coeff j.val
  change eval v p = ∑ j, f (e j)
  rw [e.sum_comp f,eval_eq]
  rw [← Finset.sum_attach p.support]
  apply Finset.sum_congr rfl
  intro j _
  simp only [f,q,rationalValue,coe_eval₂Hom,eval₂_monomial,map_one,one_mul,mul_comm]
  rfl

variable (Q : Fin m → MvPolynomial (Fin n) ℚ) (c : Fin r → Fin m)
  (b : Fin m → Vec r) (p : MvPolynomial (Fin n) ℂ)

private theorem nonzero_row (a : Vec m)
    (hp : ∀ v, eval v p = ∑ j, rationalValue v (Q j) * a j)
    (hv : ∃ v, Fits Q c b v ∧ eval v p ≠ 0) {w : Vec (r*n)} (hd : (minor Q c w).det ≠ 0)
    (hw : ∀ i, Fits Q c b (row i w)) : ∃ i, eval (row i w) p ≠ 0 := by
  let u : Vec r := fun i => ∑ j, b j i * a j
  have he (v : Vec n) (h : Fits Q c b v) : eval v p = ∑ i, rationalValue v (Q (c i)) * u i := calc
    _ = ∑ j, (∑ i, rationalValue v (Q (c i)) * b j i) * a j :=
      (hp v).trans (Finset.sum_congr rfl fun j _ => by rw [← h j])
    _ = _ := by
      simp only [Finset.sum_mul,mul_assoc,u,Finset.mul_sum]
      exact Finset.sum_comm
  by_contra! hh
  have h₀ : (minor Q c w).mulVec u = 0 := funext fun i => (he _ (hw i)).symm.trans (hh i)
  have hu := Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr hd)) (h₀.trans (Matrix.mulVec_zero _).symm)
  obtain ⟨v,hv,hn⟩ := hv
  exact hn (by rw [he v hv,hu];simp)

def region (R : ℝ) : Set (Vec (r*n+1)) :=
  {w | ‖w‖ ≤ R ∧ w 0 * rationalValue (Fin.tail w) (detForm Q c) = 1 ∧
    ∀ i, Fits Q c b (row i (Fin.tail w))}

theorem continuous_rationalValue (q : MvPolynomial (Fin n) ℚ) :
    Continuous (fun v : Vec n => rationalValue v q) := by
  simp only [rationalValue,coe_eval₂Hom,eval₂_eq_eval_map]
  exact continuous_eval _

private theorem compact_region (R : ℝ) : IsCompact (region Q c b R) := by
  have ht : Continuous (fun w : Vec (r*n+1) => Fin.tail w) :=
    continuous_pi fun i => continuous_apply i.succ
  have hu : IsClosed {w : Vec (r*n+1) | ∀ i, Fits Q c b (row i (Fin.tail w))} := by
    simp only [Fits,setOf_forall]
    refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
    have h := (continuous_row (n:=n) i).comp ht
    exact isClosed_eq ((continuous_rationalValue (Q j)).comp h) (continuous_finsetSum _
      (fun k _ => ((continuous_rationalValue (Q (c k))).comp h).mul continuous_const))
  have hb : IsCompact {w : Vec (r*n+1) | ‖w‖ ≤ R} := by
    simpa only [Metric.closedBall,dist_zero_right] using (isCompact_closedBall (0 : Vec (r*n+1)) R)
  exact hb.inter_right ((isClosed_eq
    ((continuous_apply 0).mul ((continuous_rationalValue (detForm Q c)).comp ht)) continuous_const).inter hu)

/-- Seek the row maximizing the modulus of the original polynomial.
The domains on which each row maximizes it are closed in the
compact region. -/
theorem compact_rows (a : Vec m)
    (hp : ∀ v, eval v p = ∑ j, rationalValue v (Q j) * a j)
    (hv : ∃ v, Fits Q c b v ∧ eval v p ≠ 0) (R : ℝ) :
    ∃ A : Set (Vec n), IsCompact A ∧ (∀ u ∈ A, eval u p ≠ 0) ∧
      ∀ w ∈ region Q c b R, ∃ i, row i (Fin.tail w) ∈ A := by
  classical
  let f := fun (i : Fin r) (w : Vec (r*n+1)) => row i (Fin.tail w)
  have hf (i) : Continuous (f i) :=
    (continuous_row i).comp (continuous_pi fun j => continuous_apply j.succ)
  let g := fun i w => ‖eval (f i w) p‖
  have hg (i) : Continuous (g i) := ((continuous_eval p).comp (hf i)).norm
  let K := region Q c b R
  let U := fun i => K ∩ {w | ∀ j, g j w ≤ g i w}
  have hU (i) : IsCompact (U i) := by
    apply (compact_region Q c b R).inter_right
    rw [setOf_forall]
    exact isClosed_iInter fun j => isClosed_le (hg j) (hg i)
  have hn (w : Vec (r*n+1)) (hw : w ∈ K) : ∃ i, 0 < g i w := by
    have hd := right_ne_zero_of_mul (hw.2.1.trans_ne one_ne_zero)
    rw [detForm_apply] at hd
    obtain ⟨i,hi⟩ := nonzero_row Q c b p a hp hv hd hw.2.2
    exact ⟨i,norm_pos_iff.mpr hi⟩
  refine ⟨⋃ i, f i '' U i,isCompact_iUnion fun i => (hU i).image (hf i),?_,?_⟩
  · intro u hu
    obtain ⟨i,w,hw,rfl⟩ := mem_iUnion.mp hu
    obtain ⟨j,hj⟩ := hn w hw.1
    exact norm_pos_iff.mp (hj.trans_le (hw.2 j))
  intro w hw
  obtain ⟨i,_⟩ := hn w hw
  letI : Nonempty (Fin r) := ⟨i⟩
  obtain ⟨j,hj⟩ := Finite.exists_max (fun k => g k w)
  exact ⟨j,mem_iUnion.mpr ⟨j,w,⟨hw,hj⟩,rfl⟩⟩

end
end ZilberPink.ConjugateCount.OrbitFrame
