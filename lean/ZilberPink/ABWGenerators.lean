import ZilberPink.ABWOrbit

/-!
# An elementary case of invariant-subspace detection

Suppose the action is generated, up to linear equations
on its matrix entries, by operators whose pullbacks
of integral rows are projectively integral of bounded
size. Then a transverse matrix coefficient would give
a short character on the stable finite subgroup.
-/

namespace ZilberPink.DyadicOrbit

open Module
noncomputable section

local notation "R" => ℤ_[2]

namespace ShortRows

variable {q n : ℕ}

def Frame.intrinsic (F : Frame q) (f : ZVec q) : ZVec q := fun i => dotProduct f (F.vec i)

theorem Frame.intrinsic_bound (F : Frame q) (f : ZVec q) : maxHeight (F.intrinsic f) ≤ height f * F.weight :=
  Finset.sup_le fun i _ => (dot_le _ _).trans (Nat.mul_le_mul_left _ (F.vec_bound i))

theorem Frame.test_intrinsic (F : Frame q) (f : ZVec q) : test (F.ambient (F.intrinsic f)) = test f := by
  apply LinearMap.ext
  intro x
  have he := congrArg (test f) (F.expand x)
  rw [Frame.ambient_eval]
  simpa only [map_sum,map_smul,smul_eq_mul,test_column,Frame.intrinsic,mul_comm] using he

section

variable {G : Type} [Group G] (a : Action G (Space q))

def SmallRows (g : G) (t : ℕ) : Prop :=
  ∀ f : ZVec q, ∃ (c : R) (v : ZVec q), c ≠ 0 ∧ height v ≤ t * height f ∧
    ∀ x, test v x = c * test f (a.ρ g x)

def Generated (t : ℕ) : Prop :=
  ∀ (x : Space q) (v : ZVec q), (∀ g ∈ Submonoid.closure {g | SmallRows a g t}, test v (a.ρ g x) = 0) →
    ∀ g, test v (a.ρ g x) = 0

variable {a} {F : Frame q} {J : Finset (Fin q)} {t m : ℕ} {Δ : Submodule R (Space q)}

private theorem preserves_of_small {g : G} (hg : SmallRows a g t) (hd : Δ ≤ F.space J ⊔ multiples (Space q) m)
    (hs : a.Stable Δ) (hl : ∀ f, F.Character f J Δ m → t * F.weight * F.weight < maxHeight f)
    {x : Space q} (hx : x ∈ F.space J) : a.ρ g x ∈ F.space J := by
  refine F.mem_space.mpr fun j hj => ?_
  obtain ⟨c,v,hc,hv,he⟩ := hg (F.cov j)
  have hz : ∀ k ∈ J, F.intrinsic v k = 0 := by
    by_contra! hn
    have hh : F.Character (F.intrinsic v) J Δ m := by
      refine ⟨hn,fun y hy => ?_⟩
      rw [Frame.test_intrinsic,he]
      obtain ⟨u,hu,w,hw,hw'⟩ := Submodule.mem_sup.mp (hd (hs g y hy))
      change c • F.eval j (a.ρ g y) ∈ multiples R m
      rw [← hw',map_add,F.mem_space.mp hu j hj,zero_add]
      exact (multiples R m).smul_mem c (map_multiples _ hw)
    have ht := (F.intrinsic_bound v).trans
      (Nat.mul_le_mul_right _ (hv.trans (Nat.mul_le_mul_left _ (F.cov_bound j))))
    exact (hl _ hh).not_ge ht
  have hl' : F.space J ≤ (test v).ker := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,hi,rfl⟩
    change test v (column (F.vec i)) = 0
    rw [test_column,show dotProduct v (F.vec i) = 0 from hz i hi,Int.cast_zero]
  have ht : test v x = 0 := hl' hx
  rw [he] at ht
  exact (mul_eq_zero.mp ht).resolve_left hc

theorem Generated.stable (h : Generated a t) (hd : Δ ≤ F.space J ⊔ multiples (Space q) m)
    (hs : a.Stable Δ) (hl : ∀ f, F.Character f J Δ m → t * F.weight * F.weight < maxHeight f) :
    a.Stable (F.space J) := by
  let S : Submonoid G := {
    carrier := {g | ∀ x ∈ F.space J, a.ρ g x ∈ F.space J}
    one_mem' := fun _ hx => by rw [map_one]; exact hx
    mul_mem' := fun hg hj x hx => by rw [map_mul]; exact hg _ (hj x hx) }
  have ht : Submonoid.closure {g | SmallRows a g t} ≤ S :=
    Submonoid.closure_le.mpr fun _ hg _ hx => preserves_of_small hg hd hs hl hx
  intro g x hx
  refine F.mem_space.mpr fun i hi => ?_
  exact h x (F.cov i) (fun j hj => F.mem_space.mp (ht hj x hx) i hi) g

end

open Filter

variable {Γ : ℕ → Type} [∀ i, Group (Γ i)] (I : Ultrafilter ℕ) (u m : ℕ → ℕ)
    (A : ∀ i, Action (Γ i) (Space q))

variable {I u m A}

theorem detection_of_generated {t : ℕ → ℕ} (ht : Subpower I t u)
    (hg : ∀ᶠ i in (I : Filter ℕ), Generated (A i) (t i)) : InvariantDetection I u m A := by
  intro F J Δ hF hd hl
  obtain ⟨b,_,hb⟩ := hl
  filter_upwards [hb,hg,hd,((ht.mul hF).mul hF) b] with i hbi hgi hdi hti
  refine hgi.stable hdi.2.1 hdi.2.2 fun f hf => ?_
  exact lt_of_not_ge fun he => (hbi f hf).not_ge ((Nat.pow_le_pow_left he b).trans hti)

end ShortRows

end
end ZilberPink.DyadicOrbit
