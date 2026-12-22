import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Short spanning vectors for an integral positive definite form

Minkowski gives a point in a tilted box in each new direction.
Integrality bounds the first minimum away from zero. The cost of a
spanning family then depends polynomially on the determinant.
-/

namespace ZilberPink.ShortBasis
open Set Matrix Module MeasureTheory
noncomputable section

variable {n : ℕ}
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def realVec (z : Fin n → ℤ) : Fin n → ℝ := fun i => z i

theorem box (A : Mat n) (ha : A.det ≠ 0) {δ : ℝ}
    (hd : 0 < δ) (hh : |A.det| < δ^n) :
    ∃ z : Fin n → ℤ, z ≠ 0 ∧ ∀ i, |(A *ᵥ realVec z) i| ≤ δ := by
  let b := basisOfLinearIndependentOfCardEqFinrank' A.col
    (linearIndependent_cols_of_det_ne_zero ha) (by simp)
  have hb : (b : Fin n → Fin n → ℝ) = A.col := by simp [b]
  let B := Icc (fun _ : Fin n => -δ) (fun _ => δ)
  have hs : ∀ x ∈ B, -x ∈ B := by
    rintro x ⟨hl,hr⟩
    exact ⟨fun i => neg_le_neg (hr i),fun i => neg_le.mp (hl i)⟩
  have hvol : volume (ZSpan.fundamentalDomain b) * 2^finrank ℝ (Fin n → ℝ) < volume B := by
    rw [ZSpan.volume_fundamentalDomain, hb, show Matrix.of A.col = Aᵀ from rfl, det_transpose]
    simp only [B, Real.volume_Icc_pi, finrank_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    have h : |A.det| * (2:ℝ)^n < (δ - -δ)^n := by
      rw [show δ - -δ = δ*2 by ring, mul_pow]
      exact mul_lt_mul_of_pos_right hh (by positivity)
    have ht := (ENNReal.ofReal_lt_ofReal_iff (by rw [sub_neg_eq_add]; positivity : 0 < (δ - -δ)^n)).mpr h
    simpa [ENNReal.ofReal_mul (abs_nonneg _), ENNReal.ofReal_pow, hd.le] using ht
  letI : Countable (Submodule.span ℤ (range b)).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (range b)))
  obtain ⟨x,hx,hl,hu⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (ZSpan.isAddFundamentalDomain' b volume) hs (convex_Icc _ _) hvol
  have hm : (x : Fin n → ℝ) ∈ Submodule.span ℤ (range b) := x.2
  obtain ⟨z,hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hm
  have he : A *ᵥ realVec z = (x : Fin n → ℝ) := by
    rw [← hz,hb]
    ext i
    simp [mulVec,dotProduct,realVec,mul_comm]
  refine ⟨z, ?_, fun i => by rw [he]; exact abs_le.mpr ⟨hl i,hu i⟩⟩
  intro h
  have hz0 : realVec z = 0 := by ext i; simp [realVec,h]
  rw [hz0,mulVec_zero] at he
  exact hx (Subtype.ext he.symm)

private theorem rowdet (c : Fin n → ℝ) (j : Fin n) :
    ((1 : Mat n).updateRow j c).det = c j := by
  have hh : ∑ i, c i • (1 : Mat n) i = c := by
    ext k
    simp [one_apply]
  rw [← hh,det_updateRow_sum,hh,det_one,smul_eq_mul,mul_one]

private theorem tilted (A : Mat n) (ha : A.det ≠ 0) {δ R : ℝ}
    (hd : 0 < δ) (hr : 1 ≤ R) (hh : |A.det| < R*δ^n)
    (j : Fin n) (u : Fin n → ℝ) (hu : u j = 1) (hv : ∀ i, |u i| ≤ 1)
    (hl : ∀ z : Fin n → ℤ, z ≠ 0 → ∃ i, (n+1)*δ < |(A *ᵥ realVec z) i|) :
    ∃ z : Fin n → ℤ, (∀ i, |(A *ᵥ realVec z) i| ≤ (n+R)*δ) ∧
      u ⬝ᵥ (A *ᵥ realVec z) ≠ 0 := by
  have hR := zero_lt_one.trans_le hr
  let E := (1 : Mat n).updateRow j (R⁻¹ • u)
  have he : E.det = R⁻¹ := by simp [E,rowdet,hu]
  obtain ⟨z,hz,h⟩ := box (E*A) (by rw [det_mul,he];exact mul_ne_zero (inv_ne_zero hR.ne') ha)
    hd (by rw [det_mul,he,abs_mul,abs_of_pos (inv_pos.mpr hR),inv_mul_lt_iff₀ hR]; exact hh)
  let y := A *ᵥ realVec z
  have h' : ∀ i, |(E *ᵥ y) i| ≤ δ := by simpa only [y,mulVec_mulVec] using h
  have hs (i) (hi : i ≠ j) : |y i| ≤ δ := by
    have eq : E i = (1 : Mat n) i := by ext k; simp [E,updateRow_apply,hi]
    have hh' := h' i
    change |E i ⬝ᵥ y| ≤ δ at hh'
    rw [eq] at hh'
    change |((1 : Mat n) *ᵥ y) i| ≤ δ at hh'
    simpa only [one_mulVec] using hh'
  have ht : |u ⬝ᵥ y| ≤ R*δ := by
    have eq : E j = R⁻¹ • u := by ext k; simp [E,updateRow_apply]
    have hh' := h' j
    change |E j ⬝ᵥ y| ≤ δ at hh'
    rwa [eq,smul_dotProduct,smul_eq_mul,abs_mul,abs_of_pos (inv_pos.mpr hR),
      inv_mul_le_iff₀ hR] at hh'
  have hb : |y j| ≤ |u ⬝ᵥ y| + n*δ := by
    let s := Finset.univ.erase j
    have hx : (∑ i ∈ s, u i*y i) + y j = u ⬝ᵥ y := by
      simpa only [s,hu,one_mul,dotProduct] using
        Finset.sum_erase_add Finset.univ (fun i => u i * y i) (Finset.mem_univ j)
    rw [show y j = u ⬝ᵥ y - ∑ i ∈ s, u i*y i by linarith only [hx]]
    apply (abs_sub _ _).trans
    apply add_le_add_right
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _i ∈ s, δ := Finset.sum_le_sum fun i hi => by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right (hv i) (abs_nonneg _)).trans
          (by simpa using hs i (Finset.mem_erase.mp hi).1)
      _ ≤ ∑ _i : Fin n, δ := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (by intros; exact hd.le)
      _ = _ := by simp
  obtain ⟨i,hi⟩ := hl z hz
  have hh' : δ ≤ (n+1)*δ := by nlinarith only [hd,Nat.cast_nonneg (α := ℝ) n]
  have hij : i = j := by
    by_contra hh''
    exact hi.not_ge ((hs i hh'').trans hh')
  subst i
  change (n+1)*δ < |y j| at hi
  refine ⟨z,fun i => ?_,fun hh'' => ?_⟩
  · change |y i| ≤ (n+R)*δ
    by_cases hne : i = j
    · rw [hne];linarith only [hb,ht]
    · exact (hs i hne).trans (hh'.trans (by gcongr))
  · change u ⬝ᵥ y = 0 at hh''
    rw [hh'',abs_zero] at hb
    linarith only [hb,hi,hd]

/-- Short lattice vectors span. In a putative annihilating direction
stretch the box in Minkowski's theorem until a new vector has to occur. -/
theorem spans (A : Mat n) (ha : A.det ≠ 0) {δ R : ℝ}
    (hd : 0 < δ) (hr : 1 ≤ R) (hh : |A.det| < R*δ^n)
    (hl : ∀ z : Fin n → ℤ, z ≠ 0 → ∃ i, (n+1)*δ < |(A *ᵥ realVec z) i|) :
    Submodule.span ℝ {x | ∃ z : Fin n → ℤ, realVec z = x ∧
      ∀ i, |(A *ᵥ x) i| ≤ (n+R)*δ} = ⊤ := by
  classical
  by_contra h
  obtain ⟨f,hf,hf'⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  let u : Fin n → ℝ := fun i => f (A⁻¹.col i)
  have hu (v : Fin n → ℝ) : u ⬝ᵥ (A *ᵥ v) = f v := by
    have hv : ∑ i, (A *ᵥ v) i • A⁻¹.col i = v := by
      calc
        _ = A⁻¹ *ᵥ (A *ᵥ v) := by ext i; simp [mulVec,dotProduct,mul_comm]
        _ = _ := by rw [mulVec_mulVec,nonsing_inv_mul A (isUnit_iff_ne_zero.mpr ha),one_mulVec]
    have ht := congrArg f hv
    simpa [dotProduct,u,map_sum,map_smul,mul_comm] using ht
  have hv : ∃ k, u k ≠ 0 := by
    by_contra! hn
    apply hf
    apply LinearMap.ext
    intro v
    simp [←hu,dotProduct,hn]
  obtain ⟨k,hk⟩ := hv
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun i => |u i|)
    ⟨k, Finset.mem_univ k⟩
  have hpos := (abs_pos.mpr hk).trans_le (hj k (Finset.mem_univ k))
  let w := (u j)⁻¹ • u
  obtain ⟨z,hz,hn⟩ := tilted A ha hd hr hh j w (by simp [w,abs_pos.mp hpos])
    (by
      intro i
      simp only [w,Pi.smul_apply,smul_eq_mul,abs_mul,abs_inv]
      rw [inv_mul_le_iff₀ hpos,mul_one]
      exact hj i (Finset.mem_univ i)) hl
  have he : f (realVec z) = 0 := hf' (Submodule.subset_span ⟨z,rfl,hz⟩)
  exact hn (by simp only [w,smul_dotProduct,hu,he,smul_zero])
end
end ZilberPink.ShortBasis

namespace ZilberPink.ShortBasis
open Matrix
open scoped MatrixOrder
noncomputable section
variable {n : ℕ}
abbrev Gram (n : ℕ) := Matrix (Fin n) (Fin n) ℤ
abbrev realMat (G : Gram n) := G.map (Int.castRingHom ℝ)
def quad (G : Gram n) (z : Fin n → ℤ) : ℤ := z ⬝ᵥ (G *ᵥ z)

private theorem square_bound {y : Fin n → ℝ} {H : ℝ} (h : ∀ i, |y i| ≤ H) :
    y ⬝ᵥ y ≤ (n : ℝ)*H^2 := by
  calc
    _ ≤ ∑ _i : Fin n, H^2 := Finset.sum_le_sum fun i _ => by
      simpa [← pow_two] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2
    _ = _ := by simp

theorem real_quad (G : Gram n) (z : Fin n → ℤ) :
    (quad G z : ℝ) = realVec z ⬝ᵥ (realMat G *ᵥ realVec z) := by
  simp [quad, dotProduct,mulVec,realMat,realVec]

private theorem minimum {G : Gram n} (hG : (realMat G).PosDef)
    {z : Fin n → ℤ} (hz : z ≠ 0) : (1:ℝ) ≤ quad G z := by
  have h : realVec z ≠ 0 := by
    intro he
    apply hz
    ext i
    simpa [realVec] using congrFun he i
  have hp : (0:ℝ) < quad G z := by
    rw [real_quad]
    simpa using hG.dotProduct_mulVec_pos h
  have hp' : 0 < quad G z := by exact_mod_cast hp
  exact_mod_cast (show 1 ≤ quad G z by omega)

theorem bounded_basis (n : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ G : Gram n, (realMat G).PosDef →
      Submodule.span ℝ {x | ∃ z, realVec z = x ∧
        (quad G z : ℝ) ≤ C*(1+|(G.det:ℝ)|)^2} = ⊤ := by
  let m : ℝ := n+1
  have hm : 1 ≤ m := by exact le_add_of_nonneg_left (Nat.cast_nonneg n)
  have hm' : 0 < m := zero_lt_one.trans_le hm
  let δ := (m^2)⁻¹
  have hd : 0 < δ := inv_pos.mpr (pow_pos hm' 2)
  have hd' : δ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm)
  have he : (n:ℝ)*((n+1)*δ)^2 < 1 := by
    change (n:ℝ)*(m*δ)^2 < 1
    have : m*δ = 1/m := by unfold δ; field_simp
    rw [this,div_pow,one_pow,←mul_div_assoc,mul_one,div_lt_one (pow_pos hm' 2)]
    dsimp [m]
    nlinarith only [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n:ℝ)]
  let J := m+(δ^n)⁻¹
  have hj : 1 ≤ J := hm.trans (le_add_of_nonneg_right (by positivity))
  refine ⟨m*J^2,one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ hj),fun G hG => ?_⟩
  obtain ⟨A,hA⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hG.posSemidef.nonneg
  have hA' : realMat G = Aᵀ*A := by simpa [star_eq_conjTranspose] using hA
  have hdet : (G.det:ℝ) = A.det*A.det := by
    change (Int.castRingHom ℝ) G.det = _
    rw [RingHom.map_det,show (Int.castRingHom ℝ).mapMatrix G = realMat G from rfl,
        hA',det_mul,det_transpose]
  have ha : A.det ≠ 0 := by
    have hh := hG.det_pos
    rw [hA',det_mul,det_transpose] at hh
    intro hx
    simp [hx] at hh
  have hv (z) : (quad G z : ℝ) = (A *ᵥ realVec z) ⬝ᵥ (A *ᵥ realVec z) := by
    rw [real_quad,hA',←mulVec_mulVec,dotProduct_mulVec,vecMul_transpose]
  let D := 1+|(G.det:ℝ)|
  have hD : 1 ≤ D := le_add_of_nonneg_right (abs_nonneg _)
  let R := D/δ^n
  have hr : 1 ≤ R := by
    rw [show R = D/δ^n from rfl,le_div_iff₀ (pow_pos hd n),one_mul]
    exact (pow_le_one₀ hd.le hd').trans hD
  have hh : |A.det| < R*δ^n := by
    rw [show R*δ^n = D from div_mul_cancel₀ _ (pow_ne_zero _ hd.ne')]
    unfold D
    rw [hdet,abs_mul]
    nlinarith only [sq_nonneg (|A.det|-(1:ℝ)/2)]
  have hlow (z) (hz : z ≠ 0) : ∃ i, (n+1)*δ < |(A *ᵥ realVec z) i| := by
    by_contra! hb
    have h := minimum hG hz
    rw [hv] at h
    exact he.not_ge (h.trans (square_bound hb))
  have ht := spans A ha hd hr hh hlow
  have hu : ((n:ℝ)+R)*δ ≤ J*D := by
    calc
      _ ≤ ((n:ℝ)+R) := mul_le_of_le_one_right (by positivity) hd'
      _ ≤ m*D+R := by gcongr; exact (le_add_of_nonneg_right zero_le_one).trans
                        (le_mul_of_one_le_right hm'.le hD)
      _ = _ := by unfold J R;ring
  apply top_unique
  rw [←ht]
  apply Submodule.span_mono
  rintro x ⟨z,rfl,hz⟩
  refine ⟨z,rfl,?_⟩
  rw [hv]
  calc
    _ ≤ (n:ℝ)*(J*D)^2 := square_bound (fun i => (hz i).trans hu)
    _ ≤ m*(J*D)^2 := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)
    _ = _ := by unfold D;ring

end
end ZilberPink.ShortBasis

namespace ZilberPink.ShortBasis
open Matrix Set
noncomputable section
variable {n : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ]

abbrev cm (V : Matrix ι κ ℤ) := V.map (Int.castRingHom ℂ)
abbrev cx (v : ι → ℤ) : ι → ℂ := fun i => v i
abbrev rx (v : ι → ℝ) : ι → ℂ := fun i => v i

omit [Fintype ι] in
theorem cm_vec (V : Matrix ι κ ℤ) (v : κ → ℤ) :
    cm V *ᵥ cx v = cx (V *ᵥ v) := by
  ext i
  simp [cm,cx,mulVec,dotProduct]

omit [Fintype ι] [Fintype κ] in
theorem cm_adj (V : Matrix ι κ ℤ) : cm Vᵀ = (cm V)ᴴ := by
  ext i j
  simp [cm]

private theorem quad_complex (G : Gram n) (z : Fin n → ℝ) :
    ((z ⬝ᵥ (realMat G *ᵥ z) : ℝ) : ℂ) = star (rx z) ⬝ᵥ (cm G *ᵥ rx z) := by
  simp [dotProduct,mulVec,realMat,rx,cm]

theorem positive (G : Gram n) (U : Matrix ι (Fin n) ℂ) (b : ℕ) (hb : 1 ≤ b)
    (hi : Function.Injective U.mulVec) (h : cm G = (b:ℂ) • (Uᴴ * U)) :
    (realMat G).PosDef := by
  have he : cm Gᵀ = cm G := by
    rw [cm_adj, h]
    simp
  have hh : (realMat G).IsHermitian := by
    apply Matrix.ext
    intro i j
    have ht := congrArg (fun T => (T i j).re) he
    simpa [realMat,cm] using ht
  apply PosDef.of_dotProduct_mulVec_pos hh
  intro z hz
  have hneq : U *ᵥ rx z ≠ 0 := by
    intro hf
    have h' : rx z = 0 := hi (hf.trans U.mulVec_zero.symm)
    exact hz (funext fun i => by simpa [rx] using congrFun h' i)
  have heq : ((z ⬝ᵥ (realMat G *ᵥ z) : ℝ) : ℂ) =
      (b:ℂ) * (star (U *ᵥ rx z) ⬝ᵥ (U *ᵥ rx z)) := by
    rw [quad_complex, h,smul_mulVec,dotProduct_smul,smul_eq_mul,
      ←mulVec_mulVec,dotProduct_mulVec,←star_mulVec]
  have heq' : z ⬝ᵥ (realMat G *ᵥ z) =
      (b:ℝ) * ∑ i, Complex.normSq ((U *ᵥ rx z) i) := by
    simpa [dotProduct,Complex.mul_re,Complex.normSq_apply] using congrArg Complex.re heq
  rw [star_trivial,heq']
  refine mul_pos (by positivity) (Finset.sum_pos' (fun _ _ => Complex.normSq_nonneg _) ?_)
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hneq
  exact ⟨i,Finset.mem_univ _,Complex.normSq_pos.mpr hi⟩

/-- Scalar extension of a real spanning family made up of integer vectors. -/
theorem complex_span (S : Set (Fin n → ℤ))
    (h : Submodule.span ℝ (realVec '' S) = ⊤) :
    Submodule.span ℂ (cx '' S) = ⊤ := by
  let L := Submodule.span ℂ (cx '' S)
  have ha (x : Fin n → ℝ) (hx : x ∈ Submodule.span ℝ (realVec '' S)) : rx x ∈ L := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨z,hz,rfl⟩ := hx
      have he : rx (realVec z) = cx z := by ext i; simp [rx,cx,realVec]
      exact he.symm ▸ Submodule.subset_span ⟨z,hz,rfl⟩
    | zero =>
      have he : rx (0 : Fin n → ℝ) = 0 := by ext i; simp [rx]
      rw [he]; exact L.zero_mem
    | add x y _ _ hx hy =>
      have he : rx (x+y) = rx x + rx y := by ext i; simp [rx]
      rw [he];exact L.add_mem hx hy
    | smul a x _ hx =>
      have he : rx (a • x) = (a:ℂ) • rx x := by ext i; simp [rx]
      rw [he];exact L.smul_mem _ hx
  apply top_unique
  intro v _
  have hr := ha (fun i => (v i).re) (by rw [h]; trivial)
  have hi := ha (fun i => (v i).im) (by rw [h]; trivial)
  have he : rx (fun i => (v i).re) + Complex.I • rx (fun i => (v i).im) = v := by
    funext i
    change (↑(v i).re : ℂ) + Complex.I * ↑(v i).im = v i
    rw [mul_comm,Complex.re_add_im]
  exact he ▸ L.add_mem hr (L.smul_mem _ hi)

end
end ZilberPink.ShortBasis
