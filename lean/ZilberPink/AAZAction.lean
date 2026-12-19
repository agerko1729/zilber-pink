import ZilberPink.AAZRing
import ZilberPink.DetectorAction
import ZilberPink.FrameTuple

/-!
# Low polynomials for the image of a detector
-/

namespace ZilberPink.Precision

open Filter MvPolynomial Coordinates Tensor

variable {l : Filter ℕ} {u : ℕ → ℕ} {m n r k : ℕ}

theorem LowHeight.prod {ι : Type} (t : Finset ι) {p : ℕ → ι → MvPolynomial (Fin n) ℂ}
    (hp : ∀ i, LowHeight l u (fun a => p a i)) (hu : Tendsto u l atTop) :
    LowHeight l u (fun a => ∏ i ∈ t, p a i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using lowHeight_one (I := Fin n) hu
  | @insert i t hi ih => simpa only [Finset.prod_insert hi] using (hp i).mul ih hu

local notation "ν" => n+r*r

private def LowEntry (l : Filter ℕ) (u : ℕ → ℕ) (n : ℕ) (f : Mat r → ℂ) : Prop :=
  ∃ p : MvPolynomial (Fin (n+r*r)) ℂ, LowHeight l u (fun _ => p) ∧
    ∀ z, eval z p = f (FrameTuple.matrix n r z)

private theorem LowEntry.prod {ι : Type} [Fintype ι] {f : ι → Mat r → ℂ}
    (h : ∀ i, LowEntry l u n (f i)) (hu : Tendsto u l atTop) :
    LowEntry l u n (fun T => ∏ i, f i T) := by
  choose p hp he using h
  exact ⟨∏ i, p i,LowHeight.prod Finset.univ hp hu,fun z => by simp only [map_prod,he]⟩

private theorem lowEntry_rho (hu : Tendsto u l atTop) (s t : Word r m k) :
    LowEntry l u n (fun T => rho m k T s t) := by
  have h₀ : LowEntry l u n (fun _ : Mat r => 0) := ⟨0,lowHeight_zero hu,fun _ => map_zero _⟩
  have hp (i j : Option (Fin r)) : LowEntry l u n (fun T => pad T i j) := by
    cases i <;> cases j
    · exact ⟨1,lowHeight_one hu,fun _ => map_one _⟩
    · exact h₀
    · exact h₀
    · rename_i i j
      exact ⟨X (Fin.natAdd n (finProdFinEquiv (i,j))),lowHeight_X hu _,fun _ => eval_X _⟩
  have hb (i j : Slot r m × Slot r m) : LowEntry l u n (fun T => Stack.block (act m T) i j) := by
    unfold Stack.block
    split
    · exact LowEntry.prod (fun v => hp (i.1 v) (j.1 v)) hu
    · exact h₀
  exact LowEntry.prod (fun v => hb (s v) (t v)) hu

theorem exists_low_detector_action (hu : Tendsto u l atTop) (v : ℕ → Word r m k → ℂ)
    (h : ∀ i, LowHeight l u (fun a => C (σ := Fin ν) (v a i))) :
    ∃ P : ℕ → Word r m k → MvPolynomial (Fin ν) ℂ,
      (∀ i, LowHeight l u (fun a => P a i)) ∧ ∀ a w i,
        eval w (P a i) = (rho m k (FrameTuple.matrix n r w)).mulVec (v a) i := by
  choose p hp he using fun i j : Word r m k => lowEntry_rho (n := n) hu i j
  refine ⟨fun a i => ∑ j, p i j * C (v a j),fun i => ?_,?_⟩
  · exact LowHeight.sum Finset.univ (fun j => (hp i j).mul (h j) hu) hu
  intro a w i
  simp only [map_sum,map_mul,eval_C,he,Matrix.mulVec,dotProduct]

end ZilberPink.Precision
