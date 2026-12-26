import ZilberPink.Spectrum.Products.Complement

/-!
# Row subsets of a sum of wire blocks

A frame records the original and dual bases on the same
register. The tensor entries are in the given complex place.
-/

namespace ZilberPink.Spectrum
open Matrix Presentation
noncomputable section
namespace Complement
variable {κ : Type} [Fintype κ] [DecidableEq κ]

structure Frame (D : κ → Type) (L : Type) [Fintype L] [DecidableEq L] where
  G : Matrix L L ℂ
  det : G.det ≠ 0
  u : L ↪ ∀ j, D j
  T : Blocks u

variable {D : κ → Type} {L : Type} [Fintype L] [DecidableEq L] (Q : Frame D L)

def Frame.rows := Q.G * labels Q.u
def Frame.dual := Q.G⁻¹ᵀ * labels Q.u

variable [∀ j, Fintype (D j)]
theorem Frame.full : Full Q.rows := by
  have h : Full Q.G := rank_of_isUnit _ ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr Q.det))
  exact h.mul (labels_full Q.u)

theorem Frame.dual_full : Full Q.dual := by
  have h : Full Q.G⁻¹ᵀ := by
    apply rank_of_isUnit
    rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    simp [det_transpose,det_nonsing_inv,Q.det]
  exact h.mul (labels_full Q.u)

end Complement
namespace Presentation.Data
variable (P : Data) {D : P.κ → Type} [∀ j, Fintype (D j)] {L : Type}

def slice (A : Matrix L (∀ j, D j) ℂ) (s : Finset L) :=
  P.rowVolume (A.submatrix (Subtype.val : s → L) id)

@[simp] theorem slice_empty (A : Matrix L (∀ j, D j) ℂ) : P.slice A ∅ = 0 := by
  simp [slice,rowVolume]

def allowance (k : ℕ) :=
  (∑ j, |P.h j|)*(Real.log (k:ℝ)+2*Real.log 2)+P.τ*(1/2+Real.log 2)

theorem allowance_nonneg (k : ℕ) : 0 ≤ P.allowance k := by
  have ht := P.positive
  have hl : 0 ≤ Real.log (k:ℝ) := by
    cases k with
    | zero => simp
    | succ k => apply Real.log_nonneg; exact_mod_cast Nat.succ_pos k
  unfold allowance
  positivity

end Presentation.Data
end
end ZilberPink.Spectrum

/-!
## Complement of a row subset

Order a frame with the chosen rows first and the remaining
rows last. Subtracting the whole-frame identity eliminates
the determinant. See §§B4–B5 of OpenAI, *Adelic comparison
for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation.Data
open Matrix Complement
noncomputable section
variable {L : Type} [Fintype L] [DecidableEq L]

private def split (s : Finset L) : ↥s ⊕ ↥(sᶜ) ≃ L :=
  ((Equiv.refl ↥s).sumCongr (Equiv.subtypeEquivRight fun _ => Finset.mem_compl)).trans
    (Equiv.sumCompl (· ∈ s))

variable (P : Data) {D : P.κ → Type} [∀ j, Fintype (D j)] (Q : Frame D L) (s : Finset L)

theorem slice_complement :
    |P.slice Q.rows s - P.opposite.slice Q.dual sᶜ - P.τ*Real.log ‖Q.G.det‖| ≤
      (Fintype.card L:ℝ)*P.allowance (Fintype.card Q.T.β) := by
  let e := split s
  let G := Q.G.submatrix e e
  let u := e.toEmbedding.trans Q.u
  let T : Complement.Blocks u :=
    { Q.T with
      rows := Q.T.rows.trans e.symm
      word := fun i x => by
        change Q.u (e (e.symm (Q.T.rows ⟨i,x⟩))) = _
        rw [Equiv.apply_symm_apply,Q.T.word] }
  have hg : G.det = Q.G.det := det_submatrix_equiv_self e Q.G
  have hl : part G u = Q.rows.submatrix (Subtype.val : ↥s → L) id := by
    change Q.G.submatrix Subtype.val e * (labels Q.u).submatrix e id = _
    exact submatrix_mul_equiv _ _ _ _ _
  have hr : rest G u = Q.dual.submatrix (Subtype.val : ↥(sᶜ) → L) id := by
    unfold rest G
    rw [inv_submatrix_equiv,transpose_submatrix]
    change (Q.G⁻¹)ᵀ.submatrix Subtype.val e * (labels Q.u).submatrix e id = _
    exact submatrix_mul_equiv _ _ _ _ _
  have h := P.complement G u T (hg.trans_ne Q.det)
  erw [hl,hr,hg,Fintype.card_congr e] at h
  exact h

theorem slice_missing :
    |P.slice Q.rows s - P.slice Q.rows Finset.univ - P.opposite.slice Q.dual sᶜ| ≤
      2*(Fintype.card L:ℝ)*P.allowance (Fintype.card Q.T.β) := by
  have h := P.slice_complement Q Finset.univ
  rw [Finset.compl_univ,slice_empty,sub_zero] at h
  obtain ⟨hl,hu⟩ := abs_le.mp h
  obtain ⟨hl',hu'⟩ := abs_le.mp (P.slice_complement Q s)
  exact abs_le.mpr ⟨by linarith only [hu,hl'],by linarith only [hl,hu']⟩

end
end ZilberPink.Spectrum.Presentation.Data

/-!
## Complementary volumes along a filter

After division by the common scale the error in the determinant
identity vanishes. Either the original or the corrected totals
may be used. No limit of the individual volumes is required.
See §B4 of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*.
-/

namespace ZilberPink.Spectrum.Presentation
open Filter Complement
open scoped Topology
noncomputable section

abbrev Data.rowCorrected (P : Data) (s : ℝ) {I : Type} [Fintype I] {D : P.κ → Type}
    [∀ j, Fintype (D j)] (A : Matrix I (∀ j, D j) ℂ) :=
  P.eval.rowTotal P.positive P.nonneg P.h P.place s D A

namespace Scales
variable {α : Type*} {l : Filter α} (M : Scales l)

private theorem height_decay : Tendsto (fun i => ∑ j, |(M.P i).h j|) l (𝓝 0) := by
  obtain ⟨_,hb⟩ := M.sizes
  exact squeeze_zero' (Eventually.of_forall fun i => by positivity) (hb.mono fun _ hi => hi.2.2)
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp M.large))

/-- Polynomially many wire blocks suffice. The empty register can have zero blocks. -/
theorem height_log (n : α → ℕ) (d : ℕ) (hn : ∀ᶠ i in l, (n i:ℝ) ≤ (M.B i+1)^d) :
    Tendsto (fun i => (∑ j, |(M.P i).h j|)*Real.log (n i)) l (𝓝 0) := by
  obtain ⟨C,hc⟩ := M.sizes
  have hB : Tendsto (fun i => Real.log (M.B i) / Real.sqrt (M.B i)) l (𝓝 0) := by
    simpa only [Real.sqrt_eq_rpow,Function.comp_def] using
      (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero.comp M.large
  have he := hB.const_mul (2*C*d)
  rw [mul_zero] at he
  refine squeeze_zero' (Eventually.of_forall fun i => mul_nonneg (by positivity) (Real.log_natCast_nonneg _)) ?_ he
  filter_upwards [hn,hc,M.large.eventually (eventually_ge_atTop 2)] with i hni hci hi
  have hC := (Nat.cast_nonneg _).trans hci.2.1
  have hb : 0 ≤ Real.log (M.B i) := Real.log_nonneg (by linarith)
  have hlog : Real.log (n i) ≤ d*(2*Real.log (M.B i)) := by
    rcases Nat.eq_zero_or_pos (n i) with hz|hp
    · rw [hz,Nat.cast_zero,Real.log_zero]
      positivity
    have hmul : M.B i+1 ≤ (M.B i)^2 := by nlinarith
    have ht := Real.log_le_log (Nat.cast_pos.mpr hp)
      (hni.trans (pow_le_pow_left₀ (by positivity) hmul d))
    simpa only [Real.log_pow,Nat.cast_ofNat] using ht
  refine (mul_le_mul hci.2.2 hlog (Real.log_natCast_nonneg _) (by positivity)).trans_eq ?_
  ring

theorem allowance_zero (n : α → ℕ)
    (hl : Tendsto (fun i => (∑ j, |(M.P i).h j|)*Real.log (n i)) l (𝓝 0)) :
    Tendsto (fun i => (M.P i).allowance (n i)) l (𝓝 0) := by
  obtain ⟨_,hb⟩ := M.sizes
  have ht : Tendsto (fun i => (M.P i).τ) l (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun i => (M.P i).positive.le) (hb.mono fun _ hi => hi.1)
      (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp M.large))
  simpa only [Data.allowance,zero_mul,add_zero,← mul_add] using
    (hl.add (M.height_decay.mul_const (2*Real.log 2))).add (ht.mul_const (1/2+Real.log 2))

variable {I J : α → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
    {D : ∀ i, (M.P i).κ → Type} [∀ i j, Fintype (D i j)] {C : ℝ}

theorem rowCorrection_limit (A : ∀ i, Matrix (I i) (∀ j, D i j) ℂ)
    (hc : ∀ᶠ i in l, (Fintype.card (I i):ℝ) ≤ C * M.s i) :
    Tendsto (fun i => ((M.P i).rowCorrected (M.s i) (A i) - (M.P i).rowVolume (A i))/M.s i) l (𝓝 0) := by
  have hb := M.height_decay.mul_const (1 + (max C 0)^2)
  rw [zero_mul] at hb
  refine squeeze_zero_norm' ?_ hb
  filter_upwards [hc] with i hi
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (M.pos i)]
  exact (M.P i).eval.total_error (M.P i).positive (M.P i).nonneg (M.P i).pair
    (M.P i).h (M.P i).place (Raw.rows (D i) (A i)) (M.pos i) (le_max_right C 0)
    (hi.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (M.pos i).le))

variable [∀ i, DecidableEq (I i)] [∀ i, DecidableEq (J i)]
    (G : ∀ i, Matrix (I i ⊕ J i) (I i ⊕ J i) ℂ)
    (u : ∀ i, (I i ⊕ J i) ↪ ∀ j, D i j) (T : ∀ i, Complement.Blocks (u i))
    (hg : ∀ᶠ i in l, (G i).det ≠ 0)
    (hc : ∀ᶠ i in l, (Fintype.card (I i ⊕ J i):ℝ) ≤ C * M.s i)
    (hl : Tendsto (fun i => (∑ j, |(M.P i).h j|)*Real.log (Fintype.card (T i).β)) l (𝓝 0))
include hg hc hl

theorem complement_limit :
    Tendsto (fun i => ((M.P i).rowVolume (part (G i) (u i)) -
      (M.P i).opposite.rowVolume (rest (G i) (u i)) - (M.P i).τ*Real.log ‖(G i).det‖)/M.s i) l (𝓝 0) := by
  have he := (M.allowance_zero (fun i => Fintype.card (T i).β) hl).const_mul C
  rw [mul_zero] at he
  refine squeeze_zero_norm' ?_ he
  filter_upwards [hg,hc] with i hgi hci
  rw [Real.norm_eq_abs,abs_div,abs_of_pos (M.pos i),div_le_iff₀ (M.pos i),mul_right_comm C]
  exact ((M.P i).complement (G i) (u i) (T i) hgi).trans
    (mul_le_mul_of_nonneg_right hci ((M.P i).allowance_nonneg (Fintype.card (T i).β)))

theorem complement_corrected :
    Tendsto (fun i => ((M.P i).rowCorrected (M.s i) (part (G i) (u i)) -
      (M.P i).opposite.rowCorrected (M.s i) (rest (G i) (u i)) -
        (M.P i).τ*Real.log ‖(G i).det‖)/M.s i) l (𝓝 0) := by
  have hi : ∀ᶠ i in l, (Fintype.card (I i):ℝ) ≤ C*M.s i := hc.mono fun i hh =>
    (Nat.cast_le.mpr (by rw [Fintype.card_sum]; omega)).trans hh
  have hj : ∀ᶠ i in l, (Fintype.card (J i):ℝ) ≤ C*M.s i := hc.mono fun i hh =>
    (Nat.cast_le.mpr (by rw [Fintype.card_sum]; omega)).trans hh
  have ha := M.rowCorrection_limit (fun i => part (G i) (u i)) hi
  have hb := M.opposite.rowCorrection_limit (fun i => rest (G i) (u i)) hj
  have he := ((M.complement_limit G u T hg hc hl).add ha).sub hb
  rw [add_zero,sub_zero] at he
  refine he.congr' (Eventually.of_forall fun i => ?_)
  exact (show ∀ x y z p q s : ℝ, (x-y-z)/s + (p-x)/s - (q-y)/s = (p-q-z)/s by intros; ring) _ _ _ _ _ _

end Scales
end
end ZilberPink.Spectrum.Presentation

/-!
## Uniform error controls for a product
-/

namespace ZilberPink.Spectrum.Presentation.Data
open Real
variable (P : Data)
local notation "H" => ∑ j, |P.h j|

theorem height_le_allowance (k : ℕ) : P.τ + H ≤ P.allowance k := by
  have h : (1:ℝ)/2 ≤ log 2 := by
    have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (2:ℝ)⁻¹)
    rw [log_inv] at hh
    linarith
  unfold allowance
  rw [add_comm P.τ]
  refine add_le_add (le_mul_of_one_le_right (by positivity) ?_)
    (le_mul_of_one_le_right P.positive.le ?_)
  · linarith only [h,log_natCast_nonneg k]
  · linarith only [h]

theorem allowance_mul (k l : ℕ) : P.allowance (k*l) ≤ P.allowance k + P.allowance l := by
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · simpa using P.allowance_nonneg l
  rcases Nat.eq_zero_or_pos l with rfl|hl
  · simpa using P.allowance_nonneg k
  have he : P.allowance k + P.allowance l = P.allowance (k*l) + P.allowance 1 := by
    unfold allowance
    rw [Nat.cast_mul,log_mul (by positivity) (by positivity),Nat.cast_one,log_one]
    ring
  rw [he]
  exact le_add_of_nonneg_right (P.allowance_nonneg 1)

end ZilberPink.Spectrum.Presentation.Data
