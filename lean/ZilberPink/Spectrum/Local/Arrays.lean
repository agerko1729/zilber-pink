import ZilberPink.Spectrum.Semiring
import Mathlib.Data.Real.Basic

/-!
# Nonzero arrays and changes of labels

On each leg a relabeling is a bijection of basis indices.
It preserves every entry, so arithmetic data on the entries
can be studied before passing to the restriction quotient.
-/

namespace ZilberPink.Spectrum
noncomputable section
variable {ι : Type} {K : Type*}

def Raw.Relabel (A B : Raw ι K) : Prop :=
  ∃ e : ∀ i, A.site i ≃ B.site i, ∀ x, A.val x = B.val (fun i => e i (x i))

namespace Raw
variable {F : Type*} [Field F] [Field K] (f : F →+* K)

/-- Apply a field embedding to the entries without changing the sites. -/
def mapField (A : Raw ι F) : Raw ι K := ⟨A.site, fun x => f (A.val x)⟩

theorem mapField_power_val (A : Raw ι F) (n : ℕ) (x : (A.power n).Index) :
    ((A.mapField f).power n).val x = f ((A.power n).val x) := by
  change ∏ j, f (A.val (fun i => x i j)) = f (∏ j, A.val (fun i => x i j))
  rw [map_prod]

end Raw

namespace Raw.Relabel
variable {A B C D : Raw ι K}

theorem refl (A : Raw ι K) : A.Relabel A := ⟨fun _ => Equiv.refl _, fun _ => rfl⟩

theorem symm (h : A.Relabel B) : B.Relabel A := by
  obtain ⟨e, he⟩ := h
  exact ⟨fun i => (e i).symm, fun x => by rw [he]; simp⟩

theorem trans (h : A.Relabel B) (k : B.Relabel C) : A.Relabel C := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := k
  exact ⟨fun i => (e i).trans (f i), fun x => (he x).trans (hf _)⟩

variable [Field K]

theorem same [Fintype ι] [DecidableEq ι] (h : A.Relabel B) : A.Same B :=
  h.elim same_of_val

theorem times (h : A.Relabel B) (k : C.Relabel D) : (A.times C).Relabel (B.times D) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := k
  exact ⟨fun i => (e i).prodCongr (f i), fun x => congrArg₂ (· * ·) (he _) (hf _)⟩

theorem times_assoc (A B C : Raw ι K) : ((A.times B).times C).Relabel (A.times (B.times C)) :=
  ⟨fun i => Equiv.prodAssoc (A.site i) (B.site i) (C.site i), fun _ => mul_assoc _ _ _⟩

theorem times_comm (A B : Raw ι K) : (A.times B).Relabel (B.times A) :=
  ⟨fun i => Equiv.prodComm (A.site i) (B.site i), fun _ => mul_comm _ _⟩

theorem times_one (A : Raw ι K) : (A.times one).Relabel A :=
  ⟨fun i => Equiv.prodUnique (A.site i) Unit, fun _ => mul_one _⟩

theorem power_zero (A : Raw ι K) : (A.power 0).Relabel one :=
  ⟨fun i => Equiv.ofUnique (Fin 0 → A.site i) Unit, fun _ => by simp [power, one]⟩

theorem power_succ (A : Raw ι K) (n : ℕ) : (A.power (n+1)).Relabel ((A.power n).times A) := by
  have h : (A.power (n+1)).Relabel (A.times (A.power n)) :=
    ⟨fun i => (Fin.consEquiv (fun _ : Fin (n+1) => A.site i)).symm, fun _ => Fin.prod_univ_succ _⟩
  exact h.trans (times_comm _ _)

theorem power_add (A : Raw ι K) (m n : ℕ) :
    (A.power (m+n)).Relabel ((A.power m).times (A.power n)) := by
  induction n with
  | zero => exact (times_one _).symm.trans ((refl _).times (power_zero A).symm)
  | succ n ih =>
    exact (power_succ A (m+n)).trans ((ih.times (refl A)).trans
      ((times_assoc _ _ _).trans ((refl _).times (power_succ A n).symm)))

end Raw.Relabel

abbrev Regular (ι : Type) (K : Type*) [Field K] := {A : Raw ι K // ∃ x, A.val x ≠ 0}

namespace Regular
variable [Field K]

def one : Regular ι K := ⟨Raw.one, fun _ => (), one_ne_zero⟩

def times (A B : Regular ι K) : Regular ι K := ⟨A.val.times B.val, by
  obtain ⟨x, hx⟩ := A.property
  obtain ⟨y, hy⟩ := B.property
  exact ⟨fun i => (x i, y i), mul_ne_zero hx hy⟩⟩

def power (A : Regular ι K) (n : ℕ) : Regular ι K := ⟨A.val.power n, by
  obtain ⟨x, hx⟩ := A.property
  refine ⟨fun i _ => x i, ?_⟩
  change (∏ _ : Fin n, A.val.val x) ≠ 0
  exact Finset.prod_ne_zero_iff.mpr (fun _ _ => hx)⟩

end Regular
end
end ZilberPink.Spectrum

namespace ZilberPink.Spectrum.Local
variable {ι : Type} {K : Type*} [Field K]

/-- An ordinary subadditive cost with two-sided bounds under
tensor product by each fixed nonzero array. -/
structure ValidCost (R : Raw ι K → ℝ) : Prop where
  one : R .one = 1
  nonneg : ∀ A, 0 ≤ R A
  zero : ∀ A, A.val = 0 → R A = 0
  relabel : ∀ {A B : Raw ι K}, A.Relabel B → R A = R B
  add : ∀ (A : Raw ι K) (u v : A.Index → K),
    R {A with val := u+v} ≤ R {A with val := u} + R {A with val := v}
  growth : ∀ B : Regular ι K, ∃ t : ℝ, 0 < t ∧ ∀ A,
    t * R A ≤ R (A.times B.val) ∧ R (A.times B.val) ≤ R B.val * R A

end ZilberPink.Spectrum.Local
