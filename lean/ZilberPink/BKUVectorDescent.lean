import ZilberPink.BKUVectorBox
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith

/-!
# Descent by simultaneous remainders

If the short integral members of a rational space do not span it,
a short nonmember agrees with a member modulo a larger power.
-/

namespace ZilberPink.VectorBox

variable {ι : Type} [Fintype ι]

def rational (v : ι → ℤ) : ι → ℚ := fun i => v i

def NearSpace (S : Submodule ℚ (ι → ℚ)) (M : ℕ) (w : ι → ℤ) : Prop :=
  ∃ v : ι → ℤ, rational v ∈ S ∧ ∀ i, (M:ℤ) ∣ w i - v i

def small (S : Submodule ℚ (ι → ℚ)) (b : ℕ) : Set (ι → ℚ) :=
  {u | ∃ v : ι → ℤ, rational v ∈ S ∧ (∀ i, |v i| ≤ b) ∧ rational v = u}

theorem quotient_bound {a b t h : ℕ} (ha : 2 ≤ a) (hb : 0 < b) (ht : t ≤ b)
    {v w z : ℤ} (hv : |v| ≤ (h+1:ℕ)) (hw : |w| < b) (he : (t:ℤ)*v = w + ((a:ℤ)*b)*z) :
    |z| ≤ h := by
  have hz : ((a:ℤ)*b)*|z| < (b:ℤ)*(h+1) + b := by
    calc
      ((a:ℤ)*b)*|z| = |(t:ℤ)*v - w| := by
        rw [he,add_sub_cancel_left,abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ (a:ℤ)*b)]
      _ ≤ |(t:ℤ)*v| + |w| := abs_sub _ _
      _ < (b:ℤ)*(h+1) + b := by
        rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ t)]
        exact add_lt_add_of_le_of_lt (mul_le_mul (by exact_mod_cast ht) (by simpa using hv)
          (abs_nonneg _) (by positivity)) hw
  by_contra! bad
  have h₁ : (2:ℤ)*b ≤ (a:ℤ)*b := mul_le_mul_of_nonneg_right (by exact_mod_cast ha) (by positivity)
  have h₂ : (2:ℤ)*b*(h+1) ≤ ((a:ℤ)*b)*|z| := mul_le_mul h₁ (by omega) (by positivity) (by positivity)
  nlinarith only [hz,h₂,show 0 ≤ (b:ℤ)*h by positivity]

theorem span_of_lifting (S : Submodule ℚ (ι → ℚ)) (a : ℕ) (ha : 2 ≤ a)
    (lift : ∀ w : ι → ℤ, (∀ i, |w i| < (a^(Fintype.card ι):ℕ)) →
      NearSpace S (a^(Fintype.card ι+1)) w → rational w ∈ S) :
    ∀ v : ι → ℤ, rational v ∈ S → rational v ∈ Submodule.span ℚ (small S (a^(Fintype.card ι))) := by
  let b := a^(Fintype.card ι)
  have hb : 0 < b := pow_pos (by omega) _
  let W := Submodule.span ℚ (small S b)
  have bounded (h : ℕ) : ∀ v : ι → ℤ, (∀ i, |v i| ≤ h) → rational v ∈ S → rational v ∈ W := by
    induction h with
    | zero =>
      intro v hv hs
      exact Submodule.subset_span ⟨v,hs,fun i => (hv i).trans (by positivity),rfl⟩
    | succ h ih =>
      intro v hv hs
      obtain ⟨t,w,z,ht,htb,hw,he⟩ := exists_remainder a (by omega) v
      have hd : NearSpace S (a^(Fintype.card ι+1)) w := by
        refine ⟨fun i => (t:ℤ)*v i,?_,fun i => ?_⟩
        · have eq : rational (fun i => (t:ℤ)*v i) = (t:ℚ) • rational v := by
            ext i
            simp [rational]
          rw [eq]
          exact S.smul_mem _ hs
        · refine ⟨-z i,?_⟩
          simp only [pow_succ',Nat.cast_mul,he i]
          ring
      have hs' := lift w hw hd
      have hw' : rational w ∈ W := Submodule.subset_span ⟨w,hs',fun i => (hw i).le,rfl⟩
      have eq : (t:ℚ) • rational v = rational w + ((a:ℚ)*b) • rational z := by
        ext i
        change (t:ℚ)*(v i:ℚ) = (w i:ℚ) + ((a:ℚ)*b)*(z i:ℚ)
        exact_mod_cast he i
      have hz : rational z ∈ S := by
        apply (S.smul_mem_iff (show (a:ℚ)*b ≠ 0 by positivity)).mp
        rw [← sub_eq_iff_eq_add'.mpr eq]
        exact S.sub_mem (S.smul_mem _ hs) hs'
      have hz' := ih z (fun i => quotient_bound ha hb htb (hv i) (hw i) (he i)) hz
      apply (W.smul_mem_iff (show (t:ℚ) ≠ 0 by positivity)).mp
      rw [eq]
      exact W.add_mem hw' (W.smul_mem _ hz')
  intro v hv
  refine bounded (Finset.univ.sup (fun i => (v i).natAbs)) v (fun i => ?_) hv
  rw [← Int.natCast_natAbs]
  exact Nat.cast_le.mpr (Finset.le_sup (f := fun j => (v j).natAbs) (Finset.mem_univ i))

end ZilberPink.VectorBox
