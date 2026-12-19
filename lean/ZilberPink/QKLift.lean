import ZilberPink.QKPresentation

/-!
# Lifting a nilpotence bound through a monic equation

After reduction modulo the equation, a power of the given endomorphism
lands in the reduced submodule. A further power kills the remaining
difference modulo the original submodule by the torsion estimate.
-/

namespace ZilberPink.Separation.Nilpotence

noncomputable section

variable {R B ι : Type} [CommRing R] [CommRing B]
variable {W : Submodule R (ι → R)} {T : Module.End R (ι → R)}

lemma stable_pow (hs : ∀ x ∈ W, T x ∈ W) (n : ℕ) {x : ι → R} (hx : x ∈ W) :
    (T^n) x ∈ W := by
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [pow_succ', Module.End.mul_apply]; exact hs _ ih

lemma increase_power {m n : ℕ} (hn : ∀ x, (T^m) x ∈ W) (h : m ≤ n) :
    ∀ x, (T^n) x ∈ W := by
  intro x
  rw [← Nat.add_sub_of_le h, pow_add, Module.End.mul_apply]
  exact hn _

variable [Nontrivial B] (e : R ≃+* Polynomial B) {Q : Polynomial B}

lemma lift_bound (hm : Q.Monic) (G : Set (ι → R))
    (hs : ∀ x ∈ Submodule.span R G, T x ∈ Submodule.span R G)
    (hn : ∃ N : ℕ, ∀ x, (T^N) x ∈ Submodule.span R G)
    {r : ℕ} (hr : ∀ x, e.symm Q • (T^r) x ∈ Submodule.span R G)
    {d : ℕ} (hd : ∀ A : Module.End B ((ι × Fin Q.natDegree) → B),
      (∀ y ∈ Submodule.span B (shifts e Q G), A y ∈ Submodule.span B (shifts e Q G)) →
      (∃ N : ℕ, ∀ y, (A^N) y ∈ Submodule.span B (shifts e Q G)) →
      ∀ y, (A^d) y ∈ Submodule.span B (shifts e Q G)) :
    ∀ x, (T^(r+d)) x ∈ Submodule.span R G := by
  let W := Submodule.span R G
  let U := Submodule.span B (shifts e Q G)
  obtain ⟨A, hA⟩ := exists_reduced_end e hm T
  have ha (k : ℕ) (x : ι → R) : (A^k) (reduce e Q x) = reduce e Q ((T^k) x) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, hA]
  have hU : ∀ y ∈ U, A y ∈ U := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (mem_span_shifts e G hm y).mp hy
    exact (mem_span_shifts e G hm _).mpr ⟨T x, hs _ hx, (hA x).symm⟩
  have hN : ∃ N : ℕ, ∀ y, (A^N) y ∈ U := by
    obtain ⟨N, hN⟩ := hn
    refine ⟨N, ?_⟩
    intro y
    obtain ⟨x, rfl⟩ := reduce_surjective e hm y
    exact (mem_span_shifts e G hm _).mpr ⟨_, hN x, (ha N x).symm⟩
  intro x
  have hx := hd A hU hN (reduce e Q x)
  rw [ha] at hx
  obtain ⟨y, hy, he⟩ := (mem_span_shifts e G hm _).mp hx
  obtain ⟨z, hz⟩ := (reduce_eq_iff e hm _ _).mp he.symm
  rw [pow_add, Module.End.mul_apply, sub_eq_iff_eq_add.mp hz, map_add, map_smul]
  exact W.add_mem (hr z) (stable_pow hs r hy)

end

end ZilberPink.Separation.Nilpotence
