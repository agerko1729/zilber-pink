import ZilberPink.Spectrum.Presentations.Equations

/-!
# Disk comparison for total volume

In a fixed format, total volume for independent rows is a
positive affine rescaling of the normalized log volume.
Empty row systems have total volume zero. See §§B1–B2
of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*.
-/

namespace ZilberPink.Spectrum.Adelic.Evaluation
open Raw Metric NumberField InnerProductSpace Filter
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b)
    {κ I : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype I]
    (h : κ → ℝ) (v : InfinitePlace K) (D : κ → Type) [∀ i, Fintype (D i)]

include hd in
theorem total_disk (T : ℂ → Matrix I (∀ i, D i) ℂ)
    (hf : ∀ i j, DifferentiableOn ℂ (fun z => T z i j) (ball 0 1))
    (hc : ∀ i j, ContinuousOn (fun z => T z i j) (closedBall 0 1))
    (hr : ∀ z, ‖z‖ ≤ 1 → (T z).rank = Fintype.card I) (d : ℝ) {M : ℝ}
    (hb : ∀ z, ‖z‖ = 1 → U.total ht hw h v (rows D (T z)) d ≤ M) {w : ℂ} (hm : ‖w‖ ≤ 1) :
    U.total ht hw h v (rows D (T w)) d ≤ M := by
  let Y z := rows D (T z)
  cases isEmpty_or_nonempty I
  · have he z : rowSize (Y z) = 0 := by change (Fintype.card I : ℝ) = 0; simp
    exact ((U.total_empty ht hw h v _ (he w) d).trans (U.total_empty ht hw h v _ (he 1) d).symm).le.trans
      (hb 1 norm_one)
  let m := (Fintype.card I : ℝ)
  have hp : 0 < m := Nat.cast_pos.mpr Fintype.card_pos
  let s := Placement.excess W h * m * (Real.log m - Real.log d)
  let b := (M+s)/m
  have he z (hz : ‖z‖ ≤ 1) : U.total ht hw h v (Y z) d ≤ M ↔
      U.extendedVolume ht hw h v (Y z) ≤ (b:EReal) := by
    rw [U.extendedVolume_fullRank ht hw hd h v _ (rows_ne_of_rank D (T z) (hr z hz))
      ((rows_hubRank D (T z)).trans (hr z hz)),EReal.coe_le_coe_iff]
    change m * _ - s ≤ M ↔ _ ≤ (M+s)/m
    rw [sub_le_iff_le_add,le_div_iff₀ hp,mul_comm m]
  let f (x : (Y 0).Index) z := T z (x none) (fun i => x (some i))
  apply (he w hm).mpr
  exact U.extendedVolume_harmonic ht hw hd h v (Y 0) f (fun _ => hf _ _) (fun _ => hc _ _)
    (fun _ => b) (harmonicOnNhd_const b) continuousOn_const
    (fun z hz => (he z hz.le).mp (hb z hz)) hm

theorem total_tagRows_phase (E : κ → Type) [∀ i, Fintype (E i)]
    (A : Matrix I (∀ i, D i) ℂ) (B : Matrix I (∀ i, E i) ℂ)
    (u w : ℂ) (hu : ‖u‖ = 1) (hw' : ‖w‖ = 1) (d : ℝ) :
    U.total ht hw h v (rows (fun i => D i ⊕ E i) (tagRows D E (u • A) (w • B))) d =
      U.total ht hw h v (rows (fun i => D i ⊕ E i) (tagRows D E A B)) d := by
  let X := rows (fun i => D i ⊕ E i) (tagRows D E (u • A) (w • B))
  let Y := rows (fun i => D i ⊕ E i) (tagRows D E A B)
  have he : U.hubLog ht hw (Placement.plane h) v X = U.hubLog ht hw (Placement.plane h) v Y := by
    funext r
    exact congrArg (fun p => Real.log p - (r+τ/2)*Real.log (Fintype.card I))
      (U.complex_tagRows_phase ht hw h v D E A B u w hu hw' r)
  change U.total ht hw h v X d = U.total ht hw h v Y d
  rw [total,total,hubVolume,hubVolume,he]
  rfl

end
end ZilberPink.Spectrum.Adelic.Evaluation

/-!
## Phase invariance of the joined output

On the unit circle, multiply the left equations by the output
phase. This row operation has determinant of modulus one.
Now the entire left block carries a common phase, removable
on any one tagged column leg.
-/

namespace ZilberPink.Spectrum.Adelic.Evaluation
open NumberField Presentation
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b)
    {κ I J V : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [Fintype I] [Fintype J] [Fintype V]
    (h : κ → ℝ) (v : InfinitePlace K) (d : ℝ)
    (D E : κ → Type) [∀ i, Fintype (D i)] [∀ i, Fintype (E i)]
    (A : Matrix (I ⊕ V) (∀ i, D i) ℂ) (B : Matrix (J ⊕ V) (∀ i, E i) ℂ)

include hd in
theorem rowTotal_join_phase (ha : Full A) (hb : Full B) (z : ℂ) (hz : ‖z‖ = 1) :
    U.rowTotal ht hw h v d (fun i => D i ⊕ E i) (joinRows z (pair D E A B)) =
      U.rowTotal ht hw h v d (fun i => D i ⊕ E i) (joinRows 1 (pair D E A B)) := by
  classical
  let f : ((I ⊕ J) ⊕ V) → ℂ := Sum.elim (Sum.elim (fun _ => z) (fun _ => 1)) (fun _ => 1)
  let G := Matrix.diagonal f
  have hf (i) : ‖f i‖ = 1 := by rcases i with ((i|j)|w) <;> simp [f,hz]
  have hg : ‖G.det‖ = 1 := by simp [G,Matrix.det_diagonal,norm_prod,hf]
  have hl : G * leftPart (J:=J) D A z = z • leftPart D A 1 := by
    ext ((i|j)|w) x <;> simp [G,Matrix.diagonal_mul,f,leftPart]
  have hr : G * rightPart (I:=I) E B = rightPart E B := by
    ext ((i|j)|w) x <;> simp [G,Matrix.diagonal_mul,f,rightPart]
  have hj : Full (joinRows z (pair D E A B)) := ((Full.pair D E ha hb).mix z).equations
  have hm := U.rowTotal_mul ht hw hd h v d (fun i => D i ⊕ E i) _ G
    (norm_ne_zero_iff.mp (hg.trans_ne one_ne_zero)) hj
  rw [hg, Real.log_one, mul_zero, add_zero] at hm
  rw [← hm, joinRows_eq, Raw.mul_tagRows, hl, hr, joinRows_eq]
  simpa only [rowTotal, one_smul] using U.total_tagRows_phase ht hw h v D E
    (leftPart (J:=J) D A 1) (rightPart (I:=I) E B) z 1 hz norm_one d

end
end ZilberPink.Spectrum.Adelic.Evaluation

/-!
## Swapping two presentations

Swap all column tags and the two equation blocks. The output
rows of the join at coefficient one remain unchanged.
-/

namespace ZilberPink.Spectrum.Adelic.Evaluation
open NumberField Presentation
noncomputable section

variable {κ I J V : Type} [Fintype κ] [DecidableEq κ] [Fintype I] [Fintype J]

private theorem swap_tags (D E : κ → Type) [∀ i, Fintype (D i)] [∀ i, Fintype (E i)]
    {A : Matrix I (∀ i, D i) ℂ} {B : Matrix I (∀ i, E i) ℂ}
    {A' : Matrix J (∀ i, D i) ℂ} {B' : Matrix J (∀ i, E i) ℂ} (e : I ≃ J)
    (ha : ∀ i x, A' (e i) x = A i x) (hb : ∀ i x, B' (e i) x = B i x) :
    (Raw.rows _ (Raw.tagRows D E A B)).Relabel (Raw.rows _ (Raw.tagRows E D B' A')) := by
  classical
  refine ⟨Option.rec e (fun j => Equiv.sumComm (D j) (E j)), fun x => ?_⟩
  let p := Equiv.piCongrRight fun j => Equiv.sumComm (D j) (E j)
  let z : ∀ j, D j ⊕ E j := fun j => x (some j)
  let r : I := x none
  have hl (y : ∀ j, D j) : (fun j => Sum.inr (y j)) = p z ↔ (fun j => Sum.inl (y j)) = z := by
    change p (fun j => Sum.inl (y j)) = p z ↔ _
    exact p.injective.eq_iff
  have hr (y : ∀ j, E j) : (fun j => Sum.inl (y j)) = p z ↔ (fun j => Sum.inr (y j)) = z := by
    change p (fun j => Sum.inr (y j)) = p z ↔ _
    exact p.injective.eq_iff
  change Raw.tagRows D E A B r z = Raw.tagRows E D B' A' (e r) (p z)
  simp only [Raw.tagRows,hl,hr,ha,hb]
  rw [add_comm]

variable [Nonempty κ] {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    (h : κ → ℝ) (v : InfinitePlace K) (d : ℝ)
    (D E : κ → Type) [∀ i, Fintype (D i)] [∀ i, Fintype (E i)]

theorem rowTotal_pair_comm (A : Matrix I (∀ i, D i) ℂ) (B : Matrix J (∀ i, E i) ℂ) :
    U.rowTotal ht hw h v d _ (pair D E A B) = U.rowTotal ht hw h v d _ (pair E D B A) := by
  apply U.total_relabel
  apply swap_tags D E (Equiv.sumComm I J) <;> rintro (i|j) x <;> rfl

theorem rowTotal_join_comm [Fintype V] (A : Matrix (I ⊕ V) (∀ i, D i) ℂ)
    (B : Matrix (J ⊕ V) (∀ i, E i) ℂ) :
    U.rowTotal ht hw h v d _ (joinRows 1 (pair D E A B)) =
      U.rowTotal ht hw h v d _ (joinRows 1 (pair E D B A)) := by
  simp only [joinRows_eq,leftPart,one_smul]
  apply U.total_relabel
  apply swap_tags D E ((Equiv.sumComm I J).sumCongr (Equiv.refl V)) <;>
    rintro ((i|j)|u) x <;> rfl

end
end ZilberPink.Spectrum.Adelic.Evaluation

/-!
## Valuation and monotonicity for two full row systems

The join adds outputs on the same space. The meet imposes
their equality and retains one output. Both use all the
original equations. A disk comparison proves the join
inequality. See the valuation and monotonicity arguments
in §B2 of OpenAI, *Adelic comparison for tensors and Hodge
filtrations*.
-/

namespace ZilberPink.Spectrum.Adelic.Evaluation
open NumberField Presentation
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (U : Evaluation F τ) (ht : 0 < τ) (hw : ∀ C, 0 ≤ W C)
    (hd : ∀ a b, W (Config.pair a b) = dist a b)
    {κ I J V : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [Fintype I] [Fintype J] [Fintype V]
    (h : κ → ℝ) (v : InfinitePlace K) (d : ℝ)
    (D E : κ → Type) [∀ j, Fintype (D j)] [∀ j, Fintype (E j)]

local notation "L" => fun j => D j ⊕ E j
local notation "𝒱" => U.rowTotal ht hw h v d

variable (A : Matrix (I ⊕ V) (∀ j, D j) ℂ) (B : Matrix (J ⊕ V) (∀ j, E j) ℂ)
    (ha : Full A) (hb : Full B)
local notation "T" => pair D E A B
local notation "q" => U.presented ht hw h v d

theorem presented_join_comm : q L (joinRows 1 T) =
    q (fun j => E j ⊕ D j) (joinRows 1 (pair E D B A)) := by
  unfold presented
  rw [equations_join,equations_join,U.rowTotal_join_comm ht hw h v d D E A B,
    U.rowTotal_pair_comm ht hw h v d D E (equations A) (equations B)]

include hd ha hb

theorem presented_valuation : q L (joinRows 1 T) + q L (mix (-1) T) = q D A + q E B := by
  have he : q L (joinRows (-1) T) = q L (joinRows 1 T) := by
    unfold presented
    rw [equations_join,equations_join,U.rowTotal_join_phase ht hw hd h v d D E A B ha hb (-1) (by simp)]
  rw [← he]
  exact U.presented_sum ht hw hd h v d D E A B ha hb (-1)

theorem presented_le_join : q E B ≤ q L (joinRows 1 T) := by
  classical
  have hf (i) (x) : Differentiable ℂ (fun z => joinRows z T i x) := by
    cases i with
    | inl i =>
      cases i <;> exact differentiable_const _
    | inr i =>
      change Differentiable ℂ (fun z : ℂ => z*T (.inl (.inr i)) x + T (.inr (.inr i)) x)
      fun_prop
  have hp : 𝒱 L (joinRows 0 T) ≤ 𝒱 L (joinRows 1 T) := by
    apply U.total_disk ht hw hd h v L (fun z => joinRows z T)
      (fun i x => (hf i x).differentiableOn) (fun i x => (hf i x).continuous.continuousOn)
      (fun z _ => ((Full.pair D E ha hb).mix z).equations) d
      (fun z hz => (U.rowTotal_join_phase ht hw hd h v d D E A B ha hb z hz).le) (by simp)
  rw [← U.presented_null ht hw hd h v d D E A B ha hb]
  unfold presented
  rw [equations_join,equations_join]
  exact sub_le_sub_right hp _

theorem presented_bounds :
    max (q D A) (q E B) ≤ q L (joinRows 1 T) ∧ q L (mix (-1) T) ≤ min (q D A) (q E B) := by
  have hr := U.presented_le_join ht hw hd h v d D E A B ha hb
  have hl := U.presented_le_join ht hw hd h v d E D B A hb ha
  rw [← U.presented_join_comm ht hw h v d D E A B] at hl
  have he := U.presented_valuation ht hw hd h v d D E A B ha hb
  exact ⟨max_le hl hr,le_min (by linarith only [he,hr]) (by linarith only [he,hl])⟩

end
end ZilberPink.Spectrum.Adelic.Evaluation
