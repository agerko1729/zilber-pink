import ZilberPink.ABWGenerators

/-!
# A uniform power on every stable dyadic submodule

The cardinality of the reduction of the submodule itself
is bounded by the ambient rank, even if the submodule
is far from saturated. Repeated squaring raises the
precision one step at a time.
-/

namespace ZilberPink.DyadicOrbit.Action

open Set ShortRows Module
noncomputable section
local notation "R" => ℤ_[2]

variable {Γ : Type} [Group Γ] {q : ℕ} (A : Action Γ (Space q)) {D : Submodule R (Space q)}

def periodBound (q : ℕ) : ℕ := (2^q).factorial

private theorem short_period (h : A.Stable D) (g : Γ) (x : Space q) (hx : x ∈ D) :
    ∃ n : ℕ, 0 < n ∧ n ≤ 2^q ∧ ∃ y ∈ D, A.ρ (g^n) x = x + (2:R) • y := by
  letI : Module.Free R D := Module.Free.of_basis (Submodule.basisOfPid (Pi.basisFun R (Fin q)) D).2
  let b := (finBasis R D).equivFun
  have hq : finrank R D ≤ q := by simpa [Space] using D.finrank_le
  let u := fun i : ℕ => (⟨A.ρ (g^i) x,h _ _ hx⟩ : D)
  let f := fun i : Fin (2^q+1) => reduce b (fun _ => 1) (u i.val)
  have hf : ¬ Function.Injective f := by
    intro hi
    have ht := Fintype.card_le_of_injective f hi
    rw [Fintype.card_fin,Fintype.card_fun,Fintype.card_fin,ZMod.card,pow_one] at ht
    exact (Nat.not_succ_le_self _) (ht.trans (Nat.pow_le_pow_right (by decide) hq))
  obtain ⟨i,j,he,hne⟩ := Function.not_injective_iff.mp hf
  wlog hij : i.val < j.val generalizing i j
  · exact this j i he.symm hne.symm (by omega)
  obtain ⟨y,hy⟩ := (reduce_eq_iff b 1 _ _).mp he.symm
  have hy' : A.ρ (g^j.val) x = A.ρ (g^i.val) x + (2:R) • y.val := by
    have ht := congrArg Subtype.val hy
    change (2:R)^1 • y.val = A.ρ (g^j.val) x - A.ρ (g^i.val) x at ht
    rw [pow_one] at ht
    rw [ht]
    abel
  refine ⟨j.val - i.val,by omega,by omega,A.ρ (g^i.val)⁻¹ y.val,h _ _ y.property,?_⟩
  apply (A.ρ (g^i.val)).injective
  rw [map_add,map_smul]
  have hmul (s t : Γ) (v : Space q) : A.ρ s (A.ρ t v) = A.ρ (s*t) v := by rw [map_mul]; rfl
  rw [hmul,← pow_add,Nat.add_sub_of_le hij.le,hmul,mul_inv_cancel,map_one]
  exact hy'

private theorem full_period (h : A.Stable D) (g : Γ) (x : Space q) (hx : x ∈ D) :
    ∃ y ∈ D, A.ρ (g^(periodBound q)) x = x + (2:R) • y := by
  obtain ⟨n,hn,hn',y,hy,he⟩ := A.short_period h g x hx
  obtain ⟨k,hk⟩ := Nat.dvd_factorial hn hn'
  have ht (l : ℕ) : ∃ v ∈ D, A.ρ ((g^n)^l) x = x + (2:R) • v := by
    induction l with
    | zero => exact ⟨0,D.zero_mem,by simp⟩
    | succ l ih =>
      obtain ⟨v,hv,hv'⟩ := ih
      refine ⟨y + A.ρ (g^n) v,D.add_mem hy (h _ _ hv),?_⟩
      rw [pow_succ',map_mul]
      change A.ρ (g^n) (A.ρ ((g^n)^l) x) = _
      rw [hv',map_add,map_smul,he,smul_add,add_assoc]
  rw [periodBound,hk,pow_mul]
  exact ht k

theorem power_on_stable (h : A.Stable D) (g : Γ) (k : ℕ) (x : Space q) (hx : x ∈ D) :
    ∃ y ∈ D, A.ρ (g^(periodBound q * 2^k)) x = x + (2:R)^(k+1) • y := by
  induction k generalizing x with
  | zero => simpa using A.full_period h g x hx
  | succ k ih =>
    obtain ⟨y,hy,he⟩ := ih x hx
    obtain ⟨z,hz,he'⟩ := ih y hy
    refine ⟨y + (2:R)^k • z,D.add_mem hy (D.smul_mem _ hz),?_⟩
    let s := g^(periodBound q * 2^k)
    have hs : g^(periodBound q * 2^(k+1)) = s*s := by
      rw [pow_succ,← mul_assoc,mul_two,pow_add]
    rw [hs,map_mul]
    change A.ρ s (A.ρ s x) = _
    change A.ρ s x = _ at he
    change A.ρ s y = _ at he'
    rw [he,map_add,map_smul,he,he',smul_add,smul_smul,smul_add,smul_smul]
    have ht : (2:R)^(k+1) * 2^(k+1) = 2^(k+1+1) * 2^k := by ring
    rw [ht,pow_succ (2:R) (k+1),mul_two,add_smul]
    abel

end
end ZilberPink.DyadicOrbit.Action
