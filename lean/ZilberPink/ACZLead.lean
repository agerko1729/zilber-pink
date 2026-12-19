import ZilberPink.ACWOpposed
import ZilberPink.ACZBelow

/-!
# Leading Hodge classes modulo lower weights

A limiting vector may satisfy the filtration test only
modulo lower weights. Projecting to its leading weight
removes that ambiguity.
-/

namespace ZilberPink.Coordinates.SplitLimit

open Matrix WeightEstimate Set
open scoped ComplexOrder

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B N Y : Mat r}

open HodgeMinors

variable (D : Chains N) {L : Mat r}

/-- The leading term of an untwisted filtration vector
belongs to the corresponding split step after applying
the flow at the imaginary unit. -/
def Leading (a : Fin r → ℤ) (L B : Mat r) : Prop :=
  ∀ k p v, v ∈ step a L p → D.Below k v →
    (phase N Complex.I).mulVec ((D.project k).mulVec v) ∈ step a B p

theorem leading_sup (h : Leading D a L B) {k p : ℤ} {v : Vec r} (hv : v ∈ D.level k)
    (hf : v ∈ stepSpace a L p ⊔ D.level (k-1)) :
    (phase N Complex.I).mulVec ((D.project k).mulVec v) ∈ step a B p := by
  obtain ⟨x,hx,y,hy,rfl⟩ := Submodule.mem_sup.mp hf
  have he := (D.level k).sub_mem hv (D.level_mono (show k-1 ≤ k by omega) hy)
  rw [add_sub_cancel_right] at he
  rw [mulVec_add,D.project_above ((D.mem_level _ _).mp hy) (show k-1 < k by omega),add_zero]
  exact h k p x hx ((D.mem_level _ _).mp he)

theorem star_project (hr : N.map (starRingEnd ℂ) = N) (k : ℤ) (u : Vec r) :
    star ((D.project k).mulVec u) = (D.project k).mulVec (star u) := by
  apply D.coord_ext
  intro s
  rw [← D.real_coord hr,D.project_coord,D.project_coord,← D.real_coord hr]
  split <;> simp

theorem level_star (hr : N.map (starRingEnd ℂ) = N) {k : ℤ} {u : Vec r} (h : u ∈ D.level k) :
    star u ∈ D.level k := by
  refine (D.mem_level _ _).mpr fun s hs => ?_
  rw [← D.real_coord hr,(D.mem_level _ _).mp h s hs,star_zero]

theorem Relations.prev (h : Relations w a Q B N D.Y) (hl : Leading D a L B) {k p q : ℤ} {v : Vec r}
    (hv : v ∈ D.level k) (hf : v ∈ stepSpace a L p ⊔ D.level (k-1))
    (hg : star v ∈ stepSpace a L q ⊔ D.level (k-1)) (hi : w+k < p+q) : v ∈ D.level (k-1) := by
  apply D.mem_prev k hv
  refine h.opposed D (D.Y_project k v) (leading_sup D hl hv hf) ?_ hi
  rw [star_project D h.n.1]
  exact leading_sup D hl (level_star D h.n.1 hv) hg

theorem prev_pair {u v : Vec r} (hr : N.map (starRingEnd ℂ) = N) (hu : star u = u) (hv : star v = v)
    {k : ℤ} (h : u + Complex.I • v ∈ D.level k) : u ∈ D.level k ∧ v ∈ D.level k := by
  have ht := level_star D hr h
  rw [star_add,star_smul,hu,hv,Complex.star_def,Complex.conj_I] at ht
  have hh := (D.level k).add_mem h ht
  rw [show u + Complex.I • v + (u + -Complex.I • v) = (2:ℂ) • u by module] at hh
  have h₁ := ((D.level k).smul_mem_iff (by norm_num : (2:ℂ) ≠ 0)).mp hh
  exact ⟨h₁,((D.level k).smul_mem_iff Complex.I_ne_zero).mp (by simpa using (D.level k).sub_mem h h₁)⟩

end
end ZilberPink.Coordinates.SplitLimit
