import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import ZilberPink.Spectrum.Local.Arrays

/-!
# Norms on arrays with fixed bases

At an archimedean embedding use the Euclidean norm of the entries.
At a finite place use their maximum absolute value. An empty array
has norm zero in both cases.
-/

namespace ZilberPink.Spectrum
noncomputable section

/-- The scalar absolute value and local tensor norm. Extraction
fixes the coordinates of the second factor in an arbitrary array
with the indicated product format. -/
structure LocalNorm (ι : Type) (K : Type*) [Fintype ι] [DecidableEq ι] [Field K] where
  a : AbsoluteValue K ℝ
  norm : Raw ι K → ℝ
  nonneg : ∀ A, 0 ≤ norm A
  pos : ∀ A, 0 < norm A ↔ ∃ x, A.val x ≠ 0
  one : norm .one = 1
  times : ∀ A B, norm (A.times B) = norm A * norm B
  reindex : ∀ (A B : Raw ι K) (e : ∀ i, A.site i ≃ B.site i),
    (∀ x, A.val x = B.val (fun i => e i (x i))) → norm A = norm B
  add : ∀ (A : Raw ι K) (u v : A.Index → K),
    norm {A with val := u+v} ≤ norm {A with val := u} + norm {A with val := v}
  scale : ∀ (A : Raw ι K) (c : K), norm {A with val := fun x => c * A.val x} = a c * norm A
  extract : ∀ (A B : Raw ι K) (u : (A.times B).Index → K) (y : B.Index),
    norm {A with val := fun x => u (fun i => (x i, y i))} ≤ norm {A.times B with val := u}

namespace LocalNorm
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

theorem entry_le (F : LocalNorm ι K) (A : Raw ι K) (x : A.Index) :
    F.a (A.val x) ≤ F.norm A := by
  let B : Raw ι K := .one
  have h := F.extract B A (B.times A).val x
  rw [F.times, F.one, one_mul] at h
  have he : (fun y : B.Index => (B.times A).val (fun i => (y i, x i))) =
      fun y => A.val x * B.val y := funext fun y => mul_comm _ _
  rwa [he, F.scale, F.one, mul_one] at h

variable (a : AbsoluteValue K ℝ)

private def squares (A : Raw ι K) := ∑ x, a (A.val x)^2

private theorem squares_nonneg (A : Raw ι K) : 0 ≤ squares a A :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem triangle (A : Raw ι K) (u v : A.Index → K) :
    Real.sqrt (squares a {A with val := u+v}) ≤
      Real.sqrt (squares a {A with val := u}) + Real.sqrt (squares a {A with val := v}) := by
  let S (f : A.Index → K) := ∑ x, a (f x)^2
  have h (f : A.Index → K) : (Real.sqrt (S f))^2 = S f :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  change Real.sqrt (S (u+v)) ≤ Real.sqrt (S u) + Real.sqrt (S v)
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).mp
  rw [h, add_sq, h, h]
  have hd : ∑ x, a (u x) * a (v x) ≤ Real.sqrt (S u) * Real.sqrt (S v) :=
    Real.sum_mul_le_sqrt_mul_sqrt Finset.univ _ _
  calc
    _ ≤ ∑ x, (a (u x)+a (v x))^2 :=
      Finset.sum_le_sum (fun x _ => pow_le_pow_left₀ (a.nonneg _) (a.add_le _ _) 2)
    _ = S u + 2*(∑ x, a (u x)*a (v x)) + S v := by
      simp only [S, add_sq, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ _ := by linarith only [hd]

/-- Euclidean length of the absolute values of all entries. -/
def frobenius : LocalNorm ι K where
  a := a
  norm A := Real.sqrt (squares a A)
  nonneg _ := Real.sqrt_nonneg _
  pos A := by
    rw [Real.sqrt_pos, squares, Finset.sum_pos_iff_of_nonneg (fun _ _ => sq_nonneg _)]
    simp only [Finset.mem_univ, true_and, sq_pos_iff, a.ne_zero_iff]
  one := by
    change Real.sqrt (∑ _x : ι → Unit, a 1 ^ 2) = 1
    simp
  times A B := by
    let e : A.Index × B.Index ≃ (A.times B).Index := (Equiv.arrowProdEquivProdArrow ι A.site B.site).symm
    rw [← Real.sqrt_mul (squares_nonneg a A)]
    unfold squares
    rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
    change a (A.val x * B.val y)^2 = _
    rw [a.map_mul, mul_pow]
  reindex A B e h := by
    unfold squares
    rw [← (Equiv.piCongrRight e).sum_comp]
    congr 1
    exact Finset.sum_congr rfl fun x _ => congrArg (fun z => a z ^2) (h x)
  add := triangle a
  scale A c := by
    change Real.sqrt (∑ x, a (c * A.val x)^2) = _
    simp only [a.map_mul, mul_pow, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (a.nonneg _), squares]
  extract A B u y := by
    apply Real.sqrt_le_sqrt
    let e : A.Index × B.Index ≃ (A.times B).Index := (Equiv.arrowProdEquivProdArrow ι A.site B.site).symm
    change ∑ x, a (u (e (x,y)))^2 ≤ ∑ z, a (u z)^2
    rw [← e.sum_comp, Fintype.sum_prod_type]
    exact Finset.sum_le_sum fun x _ =>
      Finset.single_le_sum (fun z _ => sq_nonneg (a (u (e (x,z))))) (Finset.mem_univ y)

def archimedean (σ : K →+* ℂ) : LocalNorm ι K := frobenius (NumberField.place σ)

theorem archimedean_norm (σ : K →+* ℂ) (A : Raw ι K) :
    (archimedean σ).norm A = Real.sqrt (∑ x, ‖σ (A.val x)‖^2) := rfl

private def entry (A : Raw ι K) (x : A.Index) : NNReal := ⟨a (A.val x), a.nonneg _⟩

private def peak (A : Raw ι K) : ℝ := (Finset.univ.sup (entry a A) : NNReal)

private theorem peak_nonneg (A : Raw ι K) : 0 ≤ peak a A := NNReal.coe_nonneg _

private theorem le_peak (A : Raw ι K) (x : A.Index) : a (A.val x) ≤ peak a A :=
  Finset.le_sup (f := entry a A) (Finset.mem_univ x)

private theorem peak_le (A : Raw ι K) {z : ℝ} (hz : 0 ≤ z) (h : ∀ x, a (A.val x) ≤ z) :
    peak a A ≤ z := by
  change Finset.univ.sup (entry a A) ≤ (⟨z,hz⟩ : NNReal)
  exact Finset.sup_le fun x _ => h x

private theorem peak_eq (A : Raw ι K) (h : 0 < peak a A) : ∃ x, peak a A = a (A.val x) := by
  have hn : (Finset.univ : Finset A.Index).Nonempty := by
    by_contra! he
    simp [peak,he] at h
  obtain ⟨x,_,hx⟩ := Finset.exists_mem_eq_sup _ hn (entry a A)
  exact ⟨x, congrArg (fun z : NNReal => (z : ℝ)) hx⟩

/-- Largest absolute value of an entry, or zero on the empty format. -/
def maximum : LocalNorm ι K where
  a := a
  norm := peak a
  nonneg := peak_nonneg a
  pos A := by
    constructor
    · intro h
      obtain ⟨x,hx⟩ := peak_eq a A h
      exact ⟨x,a.pos_iff.mp (hx ▸ h)⟩
    rintro ⟨x,hx⟩
    exact (a.pos hx).trans_le (le_peak a A x)
  one := by
    refine le_antisymm (peak_le a _ zero_le_one (fun _ => a.map_one.le)) ?_
    exact a.map_one.ge.trans (le_peak a Raw.one (fun _ => ()))
  times A B := by
    refine le_antisymm (peak_le a _ (mul_nonneg (peak_nonneg a A) (peak_nonneg a B)) ?_) ?_
    · intro x
      change a (A.val _ * B.val _) ≤ _
      rw [a.map_mul]
      exact mul_le_mul (le_peak a A _) (le_peak a B _) (a.nonneg _) (peak_nonneg a A)
    rcases (peak_nonneg a A).eq_or_lt with h | h
    · rw [← h,zero_mul]; exact peak_nonneg a _
    rcases (peak_nonneg a B).eq_or_lt with k | k
    · rw [← k,mul_zero]; exact peak_nonneg a _
    obtain ⟨x,hx⟩ := peak_eq a A h
    obtain ⟨y,hy⟩ := peak_eq a B k
    rw [hx,hy,← a.map_mul]
    exact le_peak a (A.times B) fun i => (x i,y i)
  reindex A B e h := by
    refine le_antisymm (peak_le a A (peak_nonneg a B) ?_) (peak_le a B (peak_nonneg a A) ?_)
    · intro x
      rw [h x]
      exact le_peak a B _
    intro y
    obtain ⟨x,rfl⟩ := (Equiv.piCongrRight e).surjective y
    exact (congrArg a (h x)).ge.trans (le_peak a A x)
  add A u v := by
    refine peak_le a _ (add_nonneg (peak_nonneg a _) (peak_nonneg a _)) fun x => ?_
    exact (a.add_le (u x) (v x)).trans
      (add_le_add (le_peak a {A with val := u} x) (le_peak a {A with val := v} x))
  scale A c := by
    let B := {A with val := fun x => c * A.val x}
    refine le_antisymm (peak_le a B (mul_nonneg (a.nonneg _) (peak_nonneg a A)) ?_) ?_
    · intro x
      exact (a.map_mul c (A.val x)).le.trans (mul_le_mul_of_nonneg_left (le_peak a A x) (a.nonneg c))
    rcases (peak_nonneg a A).eq_or_lt with h | h
    · rw [← h,mul_zero]; exact peak_nonneg a B
    obtain ⟨x,hx⟩ := peak_eq a A h
    rw [hx,← a.map_mul]
    exact le_peak a B x
  extract A B u y := peak_le a _ (peak_nonneg a _) fun x =>
    le_peak a {A.times B with val := u} (fun i => (x i,y i))

theorem maximum_le (A : Raw ι K) {z : ℝ} (hz : 0 ≤ z) (h : ∀ x, a (A.val x) ≤ z) :
    (maximum a).norm A ≤ z := peak_le a A hz h

theorem maximum_ultrametric (ha : ∀ x y, a (x + y) ≤ max (a x) (a y))
    (A : Raw ι K) (u v : A.Index → K) :
    (maximum a).norm {A with val := u+v} ≤
      max ((maximum a).norm {A with val := u}) ((maximum a).norm {A with val := v}) :=
  peak_le a _ ((peak_nonneg a _).trans (le_max_left _ _)) fun x =>
    (ha (u x) (v x)).trans (max_le_max (le_peak a {A with val := u} x) (le_peak a {A with val := v} x))

end LocalNorm
end
end ZilberPink.Spectrum

/-! ## Local tensor prices in multiplicative coordinates -/

namespace ZilberPink.Spectrum.Local
noncomputable section
variable {ι : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

def mask (A : Raw ι K) (i : ι) (b : A.site i → Bool) : Raw ι K :=
  {A with val := fun x => if b (x i) then A.val x else 0}

structure Price (F : LocalNorm ι K) (q : ℝ) where
  val : Raw ι K → ℝ
  nonneg : ∀ A, 0 ≤ val A
  lower : ∀ (A : Raw ι K) (x : A.Index), F.a (A.val x)^q ≤ val A
  upper : ∀ A, val A ≤ (Fintype.card A.Index : ℝ)^(1-q) * F.norm A ^ q
  one : val .one = 1
  relabel : ∀ {A B}, A.Relabel B → val A = val B
  times : ∀ A B, val (A.times B) = val A * val B
  scale : ∀ (A : Raw ι K) (c : K), val {A with val := fun x => c * A.val x} = F.a c ^ q * val A
  add : ∀ (A : Raw ι K) (u v : A.Index → K),
    val {A with val := u+v} ≤ val {A with val := u} + val {A with val := v}
  project : ∀ (A : Raw ι K) i b, val (mask A i b) ≤ val A

end
end ZilberPink.Spectrum.Local
