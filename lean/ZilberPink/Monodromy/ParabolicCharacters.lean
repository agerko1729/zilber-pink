import ZilberPink.FrickeSpinWords
import ZilberPink.MixedWordsLift
import ZilberPink.Monodromy.Quadratic
import ZilberPink.SpinLiftUnipotent

/-!
# Unipotent triples in orthogonal dimension three

The Fricke trace recursion for quaternion lifts determines the nonconstant
character. A circuit can have extra letters acting trivially in both
representations.
-/

namespace ZilberPink.Fuchsian.FrickeSpin
open Coordinates Quaternion Set
open private pull_left pull_right repeat_quat swap_quat triple from ZilberPink.FrickeSpinRecursion
noncomputable section

private def readings (q p u : H) : ℂ × ℂ × ℂ × ℂ :=
  (u.re, (u*q).re, (u*p).re, (u*q*p).re)

private theorem step₁ (q p u : H) (hq : normSq q = 1) :
    readings q p (u*q) =
      let s := readings q p u
      (s.2.1, 2*q.re*s.2.1-s.1, s.2.2.2, 2*q.re*s.2.2.2-s.2.2.1) := by
  simp only [readings, mul_assoc u q q, repeat_quat q hq, mul_sub, sub_mul,
    pull_right, pull_left, mul_one, re_sub, re_smul, smul_eq_mul]

private theorem step₂ (q p u : H) (hp : normSq p = 1) :
    readings q p (u*p) =
      let s := readings q p u
      (s.2.2.1, 2*q.re*s.2.2.1 + 2*p.re*s.2.1 + (2*(q*p).re-4*q.re*p.re)*s.1-s.2.2.2,
        2*p.re*s.2.2.1-s.1, 2*(q*p).re*s.2.2.1-(2*q.re*s.1-s.2.1)) := by
  simp only [readings]
  rw [mul_assoc u p q, mul_assoc u (p*q) p, triple q p hp, swap_quat q p,
    mul_assoc u p p, repeat_quat p hp, star_formula]
  simp only [mul_sub, mul_add, pull_right, mul_one, ←mul_assoc u q p, re_sub, re_add, re_smul,
    smul_eq_mul]

private theorem back (q p u v : H) :
    readings q p (u*star v) = (2*v.re) • readings q p u - readings q p (u*v) := by
  simp only [readings, star_formula, mul_sub, sub_mul, pull_right, pull_left, mul_one,
    re_sub, re_smul, smul_eq_mul]
  rfl

variable {G : Type*} [Group G] {a b : G} {ρ : G →* Mat 3}

structure SpinPair (ρ : G →* Mat 3) (a b : G) where
  q : H
  p : H
  unit₁ : normSq q = 1
  unit₂ : normSq p = 1
  lift₁ : ρ a = spin q
  lift₂ : ρ b = spin p

private theorem spin_inv {q : H} (hq : normSq q = 1) (he : ρ a = spin q) :
    ρ a⁻¹ = spin (star q) := by
  have ht : ρ a * spin (star q) = 1 := by
    rw [he, ←spin_mul, self_mul_star, hq, Quaternion.coe_one, spin_one]
  rw [←mul_one (ρ a⁻¹), ←ht, ←mul_assoc, ←map_mul, inv_mul_cancel, map_one, one_mul]

theorem SpinPair.match {σ : G →* Mat 3} (s : SpinPair ρ a b) (t : SpinPair σ a b)
    (hq : s.q.re = t.q.re) (hp : s.p.re = t.p.re) (hw : (s.q*s.p).re = (t.q*t.p).re)
    {g : G} (hg : g ∈ Subgroup.closure ({a, b} : Set G)) : (ρ g).trace = (σ g).trace := by
  let R (u v : H) := readings s.q s.p u = readings t.q t.p v
  have fst {u v : H} (h : R u v) : R (u*s.q) (v*t.q) := by
    unfold R
    rw [step₁ _ _ _ s.unit₁, step₁ _ _ _ t.unit₁, h, hq]
  have snd {u v : H} (h : R u v) : R (u*s.p) (v*t.p) := by
    unfold R
    rw [step₂ _ _ _ s.unit₂, step₂ _ _ _ t.unit₂, h, hq, hp, hw]
  have rev {u v l k : H} (h : R u v) (ht : R (u*l) (v*k)) (hl : l.re = k.re) :
      R (u*star l) (v*star k) := by
    unfold R
    rw [back, back, h, ht, hl]
  let C (g : G) := ∃ u v, normSq u = 1 ∧ normSq v = 1 ∧ ρ g = spin u ∧ σ g = spin v ∧ R u v
  have next {i j : G} (hi : C i) (l k : H) (hl : normSq l = 1) (hk : normSq k = 1)
      (e : ρ j = spin l) (f : σ j = spin k)
      (ht : ∀ {u v}, R u v → R (u*l) (v*k)) : C (i*j) := by
    obtain ⟨u, v, hu, hv, eu, ev, h⟩ := hi
    exact ⟨u*l, v*k, by rw [map_mul, hu, hl, mul_one], by rw [map_mul, hv, hk, mul_one],
      by rw [map_mul, eu, e, spin_mul], by rw [map_mul, ev, f, spin_mul], ht h⟩
  have h : C g := by
    refine Subgroup.closure_induction_right (p := fun i _ => C i) ?_ ?_ ?_ hg
    · exact ⟨1, 1, by simp, by simp, by simp [spin_one], by simp [spin_one],
        by simp only [R, readings, one_mul, hq, hp, hw]⟩
    · rintro i _ j (rfl | rfl) hi
      · exact next hi s.q t.q s.unit₁ t.unit₁ s.lift₁ t.lift₁ fst
      exact next hi s.p t.p s.unit₂ t.unit₂ s.lift₂ t.lift₂ snd
    rintro i _ j (rfl | rfl) hi
    · exact next hi _ _ (by rw [normSq_star, s.unit₁]) (by rw [normSq_star, t.unit₁])
        (spin_inv s.unit₁ s.lift₁) (spin_inv t.unit₁ t.lift₁) (fun h => rev h (fst h) hq)
    exact next hi _ _ (by rw [normSq_star, s.unit₂]) (by rw [normSq_star, t.unit₂])
      (spin_inv s.unit₂ s.lift₂) (spin_inv t.unit₂ t.lift₂) (fun h => rev h (snd h) hp)
  obtain ⟨u, v, hu, hv, eu, ev, he⟩ := h
  have eq : u.re = v.re := congrArg Prod.fst he
  rw [eu, ev, spin_trace, spin_trace, hu, hv, eq]

end
end ZilberPink.Fuchsian.FrickeSpin

/-!
## Unipotent triples in orthogonal degree three
-/

namespace ZilberPink.Fuchsian.FrickeSpin
open Coordinates Quaternion Matrix Set
noncomputable section

private theorem spin_neg (q : H) : spin (-q) = spin q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spin]

private theorem trace_unit {A : Mat 3} (hn : IsNilpotent (A-1)) : A.trace = 3 := by
  have h := (Matrix.isNilpotent_trace_of_isNilpotent hn).eq_zero
  simpa only [trace_sub, trace_one, Fintype.card_fin, Nat.cast_ofNat, sub_eq_zero] using h

private theorem signs {r : ℂ} (h : r^2 = 1) : r = 1 ∨ r = -1 := by
  rcases mul_eq_zero.mp (show (r-1)*(r+1) = 0 by linear_combination h) with he | he
  · exact Or.inl (sub_eq_zero.mp he)
  exact Or.inr (eq_neg_of_add_eq_zero_left he)

theorem parabolic_lift {A : Mat 3} (ho : A.transpose * A = 1) (hn : IsNilpotent (A-1)) :
    ∃ q : H, normSq q = 1 ∧ A = spin q ∧ q.re = 1 := by
  have ht := trace_unit hn
  have hs : (A*A).trace = 3 := by
    have he := (Matrix.isNilpotent_trace_of_isNilpotent (hn.pow_of_pos (by decide : (2 : ℕ) ≠ 0))).eq_zero
    simp only [pow_two, mul_sub, sub_mul, one_mul, mul_one, trace_sub, trace_one,
      Fintype.card_fin, Nat.cast_ofNat, ht] at he
    linear_combination he
  obtain ⟨c, q, hc, hq, he⟩ := lift_of_orthogonal ho
  have hh : (A*A).trace = A.trace^2 - 2*c*A.trace := by
    rw [he, smul_mul_assoc, mul_smul_comm, smul_smul, ← spin_mul, ← pow_two, hc, one_smul,
      spin_trace, trace_smul, spin_trace, map_mul, hq, mul_one, MixedWords.re_square q hq,
      smul_eq_mul, mul_pow, hc]
    linear_combination 2*(4*q.re^2-1)*hc
  rw [hs, ht] at hh
  have hc' : c = 1 := by linear_combination hh / 6
  rw [hc', one_smul] at he
  rw [he, spin_trace, hq] at ht
  rcases signs (r := q.re) (by linear_combination ht / 4) with h | h
  · exact ⟨q, hq, he, h⟩
  exact ⟨-q, by simpa using hq, by rw [spin_neg, he], by simp [h]⟩

variable {G : Type*} [Group G] {a b : G} (ρ : G →* Mat 3)

/-- Two peripheral lifts can be normalized to scalar part one. The
product has scalar part minus one unless the entire character is constant. -/
theorem exists_parabolic_pair
    (ha : (ρ a).transpose * ρ a = 1) (hb : (ρ b).transpose * ρ b = 1)
    (hu : IsNilpotent (ρ a - 1)) (hv : IsNilpotent (ρ b - 1)) (hw : IsNilpotent (ρ (a*b) - 1))
    (hn : ∃ g ∈ Subgroup.closure ({a, b} : Set G), (ρ g).trace ≠ 3) :
    ∃ t : SpinPair ρ a b, t.q.re = 1 ∧ t.p.re = 1 ∧ (t.q*t.p).re = -1 := by
  obtain ⟨q, hq, he, h⟩ := parabolic_lift ha hu
  obtain ⟨p, hp, hf, k⟩ := parabolic_lift hb hv
  let t : SpinPair ρ a b := ⟨q, p, hq, hp, he, hf⟩
  refine ⟨t, h, k, ?_⟩
  have hl := trace_unit hw
  rw [map_mul, he, hf, ←spin_mul, spin_trace, map_mul, hq, hp, mul_one] at hl
  rcases signs (r := (q*p).re) (by linear_combination hl / 4) with hm | hm
  · let e : SpinPair (1 : G →* Mat 3) a b :=
      ⟨1, 1, by simp, by simp, by simp [spin_one], by simp [spin_one]⟩
    obtain ⟨g, hg, hne⟩ := hn
    have hh := t.match e (by simpa [t, e] using h) (by simpa [t, e] using k)
      (by simpa [t, e] using hm) hg
    exact (hne (by simpa using hh)).elim
  exact hm

end
end ZilberPink.Fuchsian.FrickeSpin

/-!
## Two orthogonal characters supported on three common meridians
-/

namespace ZilberPink.Scott.Circuit
open Matrix Coordinates Fuchsian.FrickeSpin Set
noncomputable section
variable {G : Type} [Group G] {n : ℕ} {a : Fin n → G}

private theorem reverse_unipotent (ρ : G →* Coordinates.Mat 3) (g : G) (h : IsNilpotent (ρ g - 1)) :
    IsNilpotent (ρ g⁻¹ - 1) := by
  have hl : (ρ g-1) * ρ g⁻¹ = 1-ρ g⁻¹ := by rw [sub_mul, ←map_mul, mul_inv_cancel, map_one, one_mul]
  have hr : ρ g⁻¹ * (ρ g-1) = 1-ρ g⁻¹ := by rw [mul_sub, ←map_mul, inv_mul_cancel, map_one, mul_one]
  have hc : Commute (ρ g - 1) (ρ g⁻¹) := hl.trans hr.symm
  obtain ⟨m, hm⟩ := h
  have ht : IsNilpotent (1 - ρ g⁻¹) := ⟨m, by rw [←hl, hc.mul_pow, hm, zero_mul]⟩
  rw [←neg_sub]
  exact ht.neg

/-- Extra circuit letters may occur, but they must act trivially in both representations. -/
theorem ternary_trace (c : Circuit a) (ρ σ : G →* Coordinates.Mat 3)
    (ho : ∀ g, (ρ g).transpose * ρ g = 1) (hp : ∀ g, (σ g).transpose * σ g = 1)
    (hρ : ∃ g, (ρ g).trace ≠ 3) (hσ : ∃ g, (σ g).trace ≠ 3)
    (b : Fin n → ℕ) (hb : ∑ i, b i ≤ 3)
    (h : ∀ i, (ρ (a i) = 1 ∧ σ (a i) = 1) ∨
      (0 < b i ∧ IsNilpotent (ρ (a i) - 1) ∧ IsNilpotent (σ (a i) - 1))) (g : G) :
    (ρ g).trace = (σ g).trace := by
  let f := ρ.toHomUnits.prod σ.toHomUnits
  let Q (x : G) := IsNilpotent (ρ x - 1) ∧ IsNilpotent (σ x - 1)
  have ker (u : G) : u ∈ f.ker ↔ ρ u = 1 ∧ σ u = 1 := by
    change (ρ.toHomUnits u, σ.toHomUnits u) = (1, 1) ↔ _
    rw [Prod.mk.injEq, Units.ext_iff, Units.ext_iff]
    rfl
  have hi (u) (hu : Q u) : Q u⁻¹ :=
    ⟨reverse_unipotent ρ u hu.1, reverse_unipotent σ u hu.2⟩
  have hq (u : G) (hu : u ∈ f.ker) (v : G) (hv : Q v) : Q (u*v) := by
    obtain ⟨hu, hu'⟩ := (ker u).mp hu
    simpa only [Q, map_mul, hu, hu', one_mul] using hv
  obtain ⟨u, v, hu, hv, hw, hall⟩ := c.three_letters (MonoidHom.id G) (S := f.ker)
    (Q := Q) (by simp [Q]) hi hq b hb (fun i => (h i).imp (ker _).mpr id)
  let H := Subgroup.closure ({u, v} : Set G)
  have ht : ∀ x : G, ∃ y ∈ H, ρ y = ρ x ∧ σ y = σ x := by
    have hk : Subgroup.closure ({u, v} ∪ (f.ker : Set G)) ≤ (H.map f).comap f := by
      apply (Subgroup.closure_le _).mpr
      rintro x (hx | hx)
      · exact ⟨x, Subgroup.subset_closure hx, rfl⟩
      change f x ∈ H.map f
      rw [show f x = 1 from hx]
      exact (H.map f).one_mem
    intro x
    obtain ⟨y, hy, he⟩ := hk (hall ⟨x, trivial, rfl⟩)
    exact ⟨y, hy, congrArg (fun t => t.1.val) he, congrArg (fun t => t.2.val) he⟩
  obtain ⟨t, h₁, h₂, h₃⟩ := exists_parabolic_pair ρ (ho u) (ho v) hu.1 hv.1 hw.1 (by
    obtain ⟨x, hx⟩ := hρ
    obtain ⟨y, hy, he, _⟩ := ht x
    exact ⟨y, hy, by rwa [he]⟩)
  obtain ⟨s, k₁, k₂, k₃⟩ := exists_parabolic_pair σ (hp u) (hp v) hu.2 hv.2 hw.2 (by
    obtain ⟨x, hx⟩ := hσ
    obtain ⟨y, hy, _, he⟩ := ht x
    exact ⟨y, hy, by rwa [he]⟩)
  obtain ⟨y, hy, he, he'⟩ := ht g
  rw [←he, ←he']
  exact t.match s (h₁.trans k₁.symm) (h₂.trans k₂.symm) (h₃.trans k₃.symm) hy

end
end ZilberPink.Scott.Circuit
