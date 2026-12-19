import ZilberPink.RiemannMomentConstructible

/-!
# Constructibility of moment presentations over a varying punctured line
-/

namespace ZilberPink.RiemannCover.Moments

open Coordinates Set Function AffineTest
noncomputable section

variable {k d n m : ℕ} {I : Type} [Finite I] (p : MvPolynomial (Fin (k+1)) ℂ)

def ValidOn (d : ℕ) (x : Vec k) (a : Param n m) : Prop :=
  ∀ t, MvPolynomial.eval (Fin.cons t x) p ≠ 0 → ∃ v : Rows d n ℂ, Presents a t v

theorem test_validOn (f : Fin k → I) (a : Fin (width n m) → I) :
    Test {x | ValidOn p d (x ∘ f) (x ∘ a)} := by
  let J := I ⊕ Unit
  let j : J := Sum.inr ()
  have hg : Test {x : J → ℂ | MvPolynomial.eval (Fin.cons (x j) (x ∘ Sum.inl ∘ f)) p = 0} := by
    apply (Test.zero p).preimage
    exact Fin.cases (Expression.proj j) (fun i => Expression.proj (Sum.inl (f i)))
  let V := Fin d × Fin n
  have hh : Test {x : J → ℂ | ∃ v : V → ℂ, Presents (x ∘ Sum.inl ∘ a) (x j) (curry v)} := by
    apply Test.for_some
    exact test_presents (Sum.inl ∘ Sum.inl ∘ a) (Sum.inl j) (fun i j => Sum.inr (i,j))
  have h := Test.for_all (P := fun (x : I → ℂ) (t : Unit → ℂ) =>
    MvPolynomial.eval (Fin.cons (t ()) (x ∘ f)) p = 0 ∨
      ∃ v : V → ℂ, Presents (x ∘ a) (t ()) (curry v)) (hg.union hh)
  convert h using 1
  ext x
  constructor
  · intro hx t
    by_cases ht : MvPolynomial.eval (Fin.cons (t ()) (x ∘ f)) p = 0
    · exact Or.inl ht
    obtain ⟨v,hv⟩ := hx _ ht
    exact Or.inr ⟨uncurry v,hv⟩
  intro hx t ht
  obtain ⟨v,hv⟩ := (hx (fun _ => t)).resolve_left ht
  exact ⟨curry v,hv⟩

abbrev Slots (I : Type) (d n m : ℕ) := I ⊕ Fin (width n m) ⊕ Unit ⊕ (Fin d × Fin n)

namespace Slots

abbrev prev (i : I) : Slots I d n m := .inl i
abbrev coeff (i : Fin (width n m)) : Slots I d n m := .inr (.inl i)
abbrev point : Slots I d n m := .inr (.inr (.inl ()))
abbrev rows (i : Fin d) (j : Fin n) : Slots I d n m := .inr (.inr (.inr (i,j)))

def data (x : I → ℂ) (a : Param n m) (w : ℂ) (v : Rows d n ℂ) : Slots I d n m → ℂ :=
  Sum.elim x (Sum.elim a (Sum.elim (fun _ => w) (uncurry v)))

def locus (S : Set (I → ℂ)) (f : Fin k → I) (w : ℂ) (d n m : ℕ) : Set (Slots I d n m → ℂ) :=
  {x | x ∘ prev ∈ S ∧ ValidOn p d (x ∘ prev ∘ f) (x ∘ coeff) ∧ x point = w ∧
    Presents (x ∘ coeff) (x point) (fun i j => x (rows i j))}

theorem test_locus {S : Set (I → ℂ)} (hS : Test S) (f : Fin k → I) (w : ℂ) :
    Test (locus p S f w d n m) :=
  (hS.preimage (fun i => Expression.proj (prev i))).inter ((test_validOn p (prev ∘ f) coeff).inter
    ((Test.eq (Expression.proj point) (Expression.const w)).inter (test_presents coeff point rows)))

end Slots

end
end ZilberPink.RiemannCover.Moments
